/* ==========================================================================
   NetSim: packet routing and congestion simulator

   1. Constants and helpers
   2. Topology            graph of nodes and links
   3. Routing algorithms  Dijkstra, Bellman-Ford (pure functions)
   3b. Security model     firewall rules, token bucket, payloads
   3c. Import validation  allow-list checks for untrusted JSON
   4. Simulation          discrete-event engine. Never touches the DOM.
   5. Scenery             Earth, neon panel frames, stars
   6. Renderer            live canvas. Only reads simulation state.
   7. Charts              performance, cwnd, outcomes, health
   8. UI                  input, panels, import / export
   9. Main loop
   ========================================================================== */
'use strict';

/* ==========================================================================
   1. CONSTANTS AND HELPERS
   ========================================================================== */

/** Simulated milliseconds per real millisecond at 1x (30 sim ms per second). */
const TIME_SCALE = 0.03;

/**
 * Size of one simulated packet in megabits. A real 1500-byte frame would mean
 * thousands of dots per second, so each dot stands for a train of about 42.
 */
const PACKET_MBIT = 0.5;

const SAMPLE_MS = 10;        // metrics sampling period (sim ms)
const HISTORY = 160;         // samples kept for the charts (1.6 sim s)
const DV_ROUND_MS = 9;       // time between distance-vector exchanges
const BURST_SIZE = 40;
const BURST_MBPS = 500;
const DEFAULT_TTL = 16;      // router hops a packet may take
const RECEIVER_WINDOW = 96;  // upper bound for cwnd, in packets
const LOG_LIMIT = 50;

/** Hard caps that keep the tab responsive whatever the user does. */
const LIMITS = {
  nodes: 50, links: 150, rules: 12,
  fileBytes: 200 * 1024,
  active: 600,               // packets alive at once
  flood: 450,                // of which attack traffic may use this many
  eventsPerTick: 5000,       // events handled in one animation frame
};

const SYN_BACKLOG = 32;      // half-open connections a server can hold
const HALF_OPEN_MS = 120;    // how long a server waits for the final ACK

/** Utilization heatmap thresholds: green < 50%, amber 50-85%, red > 85%. */
const UTIL_AMBER = 0.5;
const UTIL_RED = 0.85;

const COLOR = { cyan: '#28c4ff', gold: '#ffc21a', violet: '#a24bff', green: '#1dfb52', amber: '#ffb01a', red: '#ff2d46' };

const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const fmtBw = (mbps) => (mbps >= 1000 ? `${+(mbps / 1000).toFixed(2)} Gbps` : `${mbps} Mbps`);
const heatColor = (u) => (u > UTIL_RED ? COLOR.red : u >= UTIL_AMBER ? COLOR.amber : COLOR.green);

/** Binary min-heap ordered by `less`. Used by Dijkstra and the event queue. */
class MinHeap {
  constructor(less) { this.less = less; this.a = []; }
  get size() { return this.a.length; }
  peek() { return this.a[0]; }
  push(item) {
    const a = this.a;
    let i = a.push(item) - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!this.less(a[i], a[p])) break;
      [a[i], a[p]] = [a[p], a[i]];
      i = p;
    }
  }
  pop() {
    const a = this.a;
    const top = a[0];
    const last = a.pop();
    if (a.length) {
      a[0] = last;
      for (let i = 0; ;) {
        const l = 2 * i + 1, r = l + 1;
        let m = i;
        if (l < a.length && this.less(a[l], a[m])) m = l;
        if (r < a.length && this.less(a[r], a[m])) m = r;
        if (m === i) break;
        [a[i], a[m]] = [a[m], a[i]];
        i = m;
      }
    }
    return top;
  }
}

/* ==========================================================================
   2. TOPOLOGY
   Node positions are fractions (0..1) of the canvas, so layouts fit any size.
   ========================================================================== */

const NODE_PREFIX = { router: 'R', host: 'PC', server: 'Server' };

/** One direction of a full-duplex link: a transmitter plus a FIFO buffer. */
const makeDirection = () => ({
  queue: [],       // packets waiting for the transmitter
  tx: null,        // packet being serialized right now
  txStart: 0,
  epoch: 0,        // bumped on a cut, which invalidates scheduled TX events
  busy: 0,         // ms spent transmitting in the current sample window
  util: 0,         // smoothed utilization, 0..1
  dropped: 0,
});

class Topology {
  constructor() { this.nodes = new Map(); this.links = new Map(); }

  static linkId(a, b) { return a < b ? `${a}|${b}` : `${b}|${a}`; }

  addNode(type, x, y, id) {
    if (!id) {
      let n = 1;
      while (this.nodes.has(NODE_PREFIX[type] + n)) n++;
      id = NODE_PREFIX[type] + n;
    }
    // acl and scrub are the firewall settings of a router.
    const node = { id, type, x, y, acl: [], scrub: false };
    this.nodes.set(id, node);
    return node;
  }

  addLink(a, b, bw, lat, buf, up = true) {
    const id = Topology.linkId(a, b);
    if (a === b || this.links.has(id)) return null;
    const link = { id, a, b, bw, lat, buf, up, dirs: [makeDirection(), makeDirection()], hot: false, lastDropLog: -1e9, tls: true, tapped: false, captures: [] };
    this.links.set(id, link);
    return link;
  }

  linkBetween(a, b) { return this.links.get(Topology.linkId(a, b)); }
  linksOf(id) { return [...this.links.values()].filter((l) => l.a === id || l.b === id); }

  /** Usable neighbours of a node: [{ id, cost }], cost = link latency in ms. */
  neighbours(id) {
    const out = [];
    for (const l of this.links.values()) {
      if (!l.up || !(l.bw > 0)) continue;                  // a link without bandwidth carries nothing
      if (l.a === id) out.push({ id: l.b, cost: l.lat });
      else if (l.b === id) out.push({ id: l.a, cost: l.lat });
    }
    return out;
  }

  /** Hosts and servers are end systems: they never forward transit traffic. */
  forwards(id) { return this.nodes.get(id).type === 'router'; }

  toJSON() {
    return {
      nodes: [...this.nodes.values()].map(({ id, type, x, y, acl, scrub }) => ({
        id, type, x: +x.toFixed(4), y: +y.toFixed(4),
        ...(type === 'router' && { scrub, acl: acl.map(({ action, proto, src, dst, rate }) => ({ action, proto, src, dst, ...(action === 'LIMIT' && { rate }) })) }),
      })),
      links: [...this.links.values()].map(({ a, b, bw, lat, buf, up, tls, tapped }) => ({ a, b, bandwidth: bw, latency: lat, buffer: buf, up, tls, tapped })),
    };
  }
}

/* ==========================================================================
   3. ROUTING ALGORITHMS
   A routing table is Map<destination, { next, cost, hops }>.
   Equal costs are resolved in favour of fewer hops.
   ========================================================================== */

const better = (cost, hops, cur) => !cur || cost < cur.cost || (cost === cur.cost && hops < cur.hops);

/**
 * DIJKSTRA (link state). Every router knows the whole graph and solves it alone.
 *
 *   dist(src) = 0, all others infinity
 *   repeat: take the unvisited node u with the smallest dist(u)
 *           for each neighbour v:  dist(v) = min(dist(v), dist(u) + w(u,v))
 *
 * w(u,v) is link latency. It is always positive, so a node is final the moment
 * it leaves the heap. Cost with a binary heap: O((V + E) log V).
 */
function dijkstra(topo, src) {
  const table = new Map([[src, { next: src, cost: 0, hops: 0 }]]);
  const done = new Set();
  const heap = new MinHeap((a, b) => a.cost < b.cost || (a.cost === b.cost && a.hops < b.hops));
  heap.push({ id: src, cost: 0, hops: 0 });

  while (heap.size) {
    const u = heap.pop();
    if (done.has(u.id)) continue;                          // stale heap entry
    done.add(u.id);
    if (u.id !== src && !topo.forwards(u.id)) continue;    // no transit via hosts
    for (const v of topo.neighbours(u.id)) {
      const cost = u.cost + v.cost;
      const hops = u.hops + 1;
      if (!better(cost, hops, table.get(v.id))) continue;
      // The first hop is inherited from u, unless u is the source itself.
      table.set(v.id, { next: u.id === src ? v.id : table.get(u.id).next, cost, hops });
      heap.push({ id: v.id, cost, hops });
    }
  }
  table.delete(src);
  return table;
}

/**
 * BELLMAN-FORD (distance vector). Nodes only talk to direct neighbours.
 * In each synchronous round every node x hears its neighbours' last vectors:
 *
 *   D[k](x, y) = min over neighbours v of  { w(x,v) + D[k-1](v, y) }
 *
 * After round k every shortest path of at most k hops is known, so it settles
 * within V - 1 rounds. All rounds are returned so that the simulation can
 * install them one at a time and show convergence spreading hop by hop.
 *
 * Distances restart from round 0 after each topology change. That avoids the
 * count-to-infinity problem of a protocol that keeps stale distances.
 *
 * @returns {Array<Map<string, Map>>} rounds[k].get(node) = table after round k
 */
function bellmanFord(topo) {
  const ids = [...topo.nodes.keys()];
  const adj = new Map(ids.map((id) => [id, topo.neighbours(id)]));
  let prev = new Map(ids.map((id) => [id, new Map([[id, { next: id, cost: 0, hops: 0 }]])]));
  const rounds = [prev];

  for (let k = 1; k < ids.length; k++) {
    const cur = new Map();
    let changed = false;
    for (const x of ids) {
      const table = new Map(prev.get(x));
      for (const v of adj.get(x)) {
        for (const [y, entry] of prev.get(v.id)) {
          if (y === x || (y !== v.id && !topo.forwards(v.id))) continue;
          const cost = v.cost + entry.cost;
          const hops = entry.hops + 1;
          if (better(cost, hops, table.get(y))) {
            table.set(y, { next: v.id, cost, hops });
            changed = true;
          }
        }
      }
      cur.set(x, table);
    }
    if (!changed) break;                                   // converged early
    rounds.push(cur);
    prev = cur;
  }
  for (const round of rounds) for (const [id, table] of round) {
    if (table.has(id)) { const t = new Map(table); t.delete(id); round.set(id, t); }
  }
  return rounds;
}

/* ==========================================================================
   3b. SECURITY MODEL (pure helpers)
   Everything here is simulated. No real traffic is sent and no real
   encryption is performed.
   ========================================================================== */

const PROTOCOLS = ['ANY', 'TCP', 'UDP', 'ICMP', 'SYN'];

/** Demo payloads. The credentials are made up. */
const PAYLOADS = {
  TCP: ['POST /login user=alice&password=Demo-1234', 'GET /account Cookie: session=7f3a91c2', 'POST /pay card=4111-1111-1111-1111', '{"from":"alice","msg":"Meet at 6 pm"}'],
  UDP: ['DNS query A shop.example', 'RTP video frame 640x360', 'NTP client request v4', 'DNS query AAAA mail.example'],
};

function plainPayload(p) {
  if (p.syn) return 'None (SYN opens a connection)';
  if (p.proto === 'ICMP') return 'Time Exceeded (type 11, code 0)';
  if (p.cls === 'attack') return 'X'.repeat(32);
  return PAYLOADS[p.proto][p.id % PAYLOADS[p.proto].length];
}

/**
 * What an eavesdropper sees on a TLS link: a record header, then bytes with no
 * visible relation to the text. This is a keystream XOR for illustration only,
 * not real cryptography.
 */
function cipherText(text, seed) {
  let s = (seed * 2654435761) >>> 0 || 1;
  const hex = (n) => n.toString(16).padStart(2, '0');
  const body = [...text.slice(0, 22)].map((ch) => {
    s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0;
    return hex((ch.charCodeAt(0) ^ s) & 255);
  });
  return ['17', '03', '03', hex(text.length >> 8), hex(text.length & 255), ...body].join(' ');
}

/** Payload as it appears on a given link. */
const payloadOn = (p, link) => (link && link.tls ? cipherText(plainPayload(p), p.id) : plainPayload(p));

/**
 * Firewall rule. `rate` is only used by LIMIT rules.
 * hits, buckets and the log fields are run-time state and are never exported.
 */
const makeRule = ({ action, proto, src, dst, rate }, quick = false) => ({
  action, proto, src, dst, rate, quick, hits: 0, buckets: new Map(), pending: 0, loggedAt: -1e9,
});

const matches = (rule, p) =>
  (rule.proto === 'ANY' || (rule.proto === 'SYN' ? p.syn : rule.proto === p.proto)) &&
  (rule.src === 'any' || rule.src === p.src) && (rule.dst === 'any' || rule.dst === p.dst);

function ruleText(r) {
  const what = r.action === 'BLOCK' ? `BLOCK ${r.proto}` : `LIMIT ${r.proto} > ${r.rate} pkt/s`;
  return r.src === 'any' && r.dst === 'any' ? what : `${what} ${r.src} → ${r.dst}`;
}

/**
 * TOKEN BUCKET, one per source address:
 *
 *   tokens = min(burst, tokens + elapsed_seconds * rate)
 *   a packet passes if tokens >= 1, and then costs one token
 *
 * Separate buckets stop one noisy sender from using up everyone's allowance.
 */
function takeToken(rule, src, now) {
  const burst = Math.max(2, rule.rate * 0.05);
  const b = rule.buckets.get(src) || { tokens: burst, at: now };
  b.tokens = Math.min(burst, b.tokens + ((now - b.at) / 1000) * rule.rate);
  b.at = now;
  rule.buckets.set(src, b);
  if (b.tokens < 1) return false;
  b.tokens--;
  return true;
}

/* ==========================================================================
   3c. IMPORT VALIDATION
   Imported files are untrusted. The validator uses an allow-list: every object
   may hold only known keys, every value is type and range checked, and the
   topology is rebuilt from fresh objects. Nothing from the file is merged or
   assigned by key, so "__proto__" and "constructor" cannot reach a prototype.
   ========================================================================== */

const isObject = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);

const check = {
  fail(where, problem) { throw new RangeError(`${where} ${problem}`); },
  /** Plain object with all required keys and no unknown ones. */
  object(v, where, required, optional = []) {
    if (!isObject(v)) this.fail(where, 'must be an object');
    for (const key of Object.keys(v)) if (!required.includes(key) && !optional.includes(key)) this.fail(where, 'has an unexpected key');
    for (const key of required) if (!Object.hasOwn(v, key)) this.fail(where, `is missing "${key}"`);
    return v;
  },
  list(v, where, max) {
    if (!Array.isArray(v)) this.fail(where, 'must be a list');
    if (v.length > max) this.fail(where, `has ${v.length} entries, the limit is ${max}`);
    return v;
  },
  number(v, where, lo, hi, whole = false) {
    if (typeof v !== 'number' || !Number.isFinite(v) || (whole && !Number.isInteger(v))) this.fail(where, `must be a ${whole ? 'whole ' : ''}number`);
    if (v < lo || v > hi) this.fail(where, `must be between ${lo} and ${hi}`);
    return v;
  },
  text(v, where, pattern) {
    if (typeof v !== 'string' || !pattern.test(v)) this.fail(where, 'contains characters that are not allowed');
    return v;
  },
  flag(v, where) { if (typeof v !== 'boolean') this.fail(where, 'must be true or false'); return v; },
  oneOf(v, where, options) { if (!options.includes(v)) this.fail(where, 'has an unknown value'); return v; },
};

const ID_PATTERN = /^[A-Za-z0-9_-]{1,14}$/;
const NAME_PATTERN = /^[\w .,()+-]{1,40}$/;

/** Parses file text into { topo, src, dst, name }. Throws a readable error. */
function parseTopology(text) {
  if (text.length > LIMITS.fileBytes) check.fail('The file', `is larger than ${LIMITS.fileBytes / 1024} KB`);
  let data;
  try { data = JSON.parse(text); } catch { check.fail('The file', 'is not valid JSON'); }
  check.object(data, 'The file', ['nodes', 'links'], ['app', 'version', 'name', 'source', 'destination']);
  if ('app' in data) check.oneOf(data.app, '"app"', ['NetSim']);
  if ('version' in data) check.oneOf(data.version, '"version"', [1, 2]);
  const name = 'name' in data ? check.text(data.name, '"name"', NAME_PATTERN) : 'Imported topology';
  const topo = new Topology();

  check.list(data.nodes, '"nodes"', LIMITS.nodes).forEach((n, i) => {
    const at = `Node ${i + 1}`;
    check.object(n, at, ['id', 'type', 'x', 'y'], ['acl', 'scrub']);
    const id = check.text(n.id, `${at} id`, ID_PATTERN);
    if (topo.nodes.has(id) || id === 'any') check.fail(at, 'has a duplicate or reserved id');
    topo.addNode(check.oneOf(n.type, `${at} type`, ['router', 'host', 'server']), check.number(n.x, `${at} x`, 0, 1), check.number(n.y, `${at} y`, 0, 1), id);
  });

  const nodeRef = (v, at, extra = []) => {
    if (typeof v !== 'string' || !(topo.nodes.has(v) || extra.includes(v))) check.fail(at, 'refers to a missing node');
    return v;
  };
  data.nodes.forEach((n, i) => {                           // second pass: rules may name any node
    const node = topo.nodes.get(n.id), at = `Node ${i + 1}`;
    if (!('acl' in n) && !('scrub' in n)) return;
    if (node.type !== 'router') check.fail(at, 'has firewall settings but is not a router');
    if ('scrub' in n) node.scrub = check.flag(n.scrub, `${at} scrub`);
    if ('acl' in n) node.acl = check.list(n.acl, `${at} acl`, LIMITS.rules).map((r, j) => {
      const rule = `${at} rule ${j + 1}`;
      check.object(r, rule, ['action', 'proto', 'src', 'dst'], ['rate']);
      const action = check.oneOf(r.action, `${rule} action`, ['BLOCK', 'LIMIT']);
      return makeRule({
        action, proto: check.oneOf(r.proto, `${rule} proto`, PROTOCOLS),
        src: nodeRef(r.src, `${rule} src`, ['any']), dst: nodeRef(r.dst, `${rule} dst`, ['any']),
        rate: action === 'LIMIT' ? check.number(r.rate, `${rule} rate`, 1, 5000, true) : 0,
      });
    });
  });

  check.list(data.links, '"links"', LIMITS.links).forEach((l, i) => {
    const at = `Link ${i + 1}`;
    check.object(l, at, ['a', 'b', 'bandwidth', 'latency'], ['buffer', 'up', 'tls', 'tapped']);
    const link = topo.addLink(nodeRef(l.a, at), nodeRef(l.b, at),
      check.number(l.bandwidth, `${at} bandwidth`, 1, 10000), check.number(l.latency, `${at} latency`, 1, 500),
      'buffer' in l ? check.number(l.buffer, `${at} buffer`, 1, 200, true) : 12,
      'up' in l ? check.flag(l.up, `${at} up`) : true);
    if (!link) check.fail(at, 'is a duplicate or joins a node to itself');
    if ('tls' in l) link.tls = check.flag(l.tls, `${at} tls`);
    if ('tapped' in l) link.tapped = check.flag(l.tapped, `${at} tapped`);
  });

  const end = (key) => (data[key] == null ? null : nodeRef(data[key], `"${key}"`));
  return { topo, src: end('source'), dst: end('destination'), name };
}

/* ==========================================================================
   4. SIMULATION (discrete-event engine)
   State only changes inside events, which run in timestamp order:

     EMIT    constant-rate source sends one packet
     BURST   one packet of a manual burst
     FLOOD   an attacking host sends one packet
     SYN     the TCP sender (re)tries to open its connection
     TXDONE  a transmitter finished putting a packet on the wire
     ARRIVE  a packet reached the far end of a link
     ACK     the TCP sender learns of a delivery
     LOSS    the TCP sender learns of a drop
     DV      the next distance-vector round is installed
     SAMPLE  periodic metrics sampling
   ========================================================================== */

class Simulation {
  /** @param hooks { onLog(kind, text), onDrop(packet, place, reason), onAlert(kind, text) } */
  constructor(hooks = {}) {
    this.hooks = { onLog() {}, onDrop() {}, onAlert() {}, ...hooks };
    this.topo = new Topology();
    this.src = null;
    this.dst = null;
    this.algorithm = 'dijkstra';
    this.streaming = true;
    this.tcpEnabled = true;
    this.rate = 150;
    this.ttl = DEFAULT_TTL;
    this.tables = new Map();
    this.path = null;
    this.reset();
  }

  log(kind, text) { this.hooks.onLog(kind, text); }

  /* ---------- Lifecycle ---------- */

  /** Clears packets, clock and metrics. Topology and settings stay. */
  reset() {
    this.now = 0;
    this.seq = 0;
    this.events = new MinHeap((a, b) => a.t < b.t || (a.t === b.t && a.seq < b.seq));
    this.packets = new Set();
    this.packetId = 0;
    // Separate books: the user's own traffic, attack traffic, ICMP messages.
    const tally = () => ({ sent: 0, delivered: 0, overflow: 0, cut: 0, noroute: 0, blocked: 0, ttl: 0, live: 0 });
    this.tally = { user: tally(), attack: tally(), control: tally() };
    this.stats = this.tally.user;
    this.floods = new Map();         // attacking host -> { dst, type, rate, run }
    this.loop = null;                // injected misconfiguration { a, b, dst }
    this.backlog = new Map();        // server -> expiry times of half-open connections
    this.scrubber = new Map();       // router|source -> suspicion state
    this.icmpAt = new Map();         // router -> time of its last ICMP message
    this.quiet = new Map();          // log throttle
    for (const n of this.topo.nodes.values()) for (const rule of n.acl) Object.assign(rule, { hits: 0, buckets: new Map(), pending: 0, loggedAt: -1e9 });
    this.latencies = [];
    this.history = [];
    this.window = [];
    this.sentInSample = 0;
    this.deliveredInSample = 0;
    this.droppedInSample = 0;
    this.latencyInSample = 0;
    this.flowId = (this.flowId || 0) + 1;
    for (const l of this.topo.links.values()) {
      l.dirs = [makeDirection(), makeDirection()];
      l.hot = false;
      l.lastDropLog = -1e9;
      l.captures = [];
    }
    this.dv = null;
    this.computeRoutes(undefined, true);                   // start from a settled network
    this.schedule(SAMPLE_MS, 'SAMPLE');
    this.restartFlow();
  }

  load(topo, src, dst) {
    this.topo = topo;
    this.src = src;
    this.dst = dst;
    this.tables = new Map();
    this.path = null;
    this.reset();
  }

  schedule(delay, type, data) { this.events.push({ t: this.now + delay, seq: this.seq++, type, ...data }); }

  /**
   * Runs every event due within the next `ms` of simulated time. If a flood
   * produces more events than one frame should handle, simulated time falls
   * behind instead of the browser tab.
   */
  advance(ms) {
    const until = this.now + ms;
    let budget = LIMITS.eventsPerTick;
    while (this.events.size && this.events.peek().t <= until) {
      if (budget-- === 0) return;
      const e = this.events.pop();
      this.now = e.t;
      this[`on${e.type}`](e);
    }
    this.now = until;
  }

  /** Logs at most once per `gap` simulated ms for each key. */
  logOnce(key, gap, kind, text) {
    if (this.now - (this.quiet.get(key) ?? -1e9) < gap) return;
    this.quiet.set(key, this.now);
    this.log(kind, text);
  }

  get dropped() { return this.lost(this.stats); }
  lost(t) { return t.overflow + t.cut + t.noroute + t.blocked + t.ttl; }
  get lossRate() { const n = this.stats.delivered + this.dropped; return n ? this.dropped / n : 0; }
  get avgLatency() { const l = this.latencies; return l.length ? l.reduce((a, b) => a + b, 0) / l.length : null; }
  /** Bandwidth of the slowest link on the active route, in Mbps. */
  get capacity() { return this.path ? Math.min(...this.path.slice(1).map((id, i) => this.topo.linkBetween(this.path[i], id)?.bw ?? Infinity)) : 0; }
  get routeCost() { return this.path ? this.tables.get(this.src).get(this.dst).cost : null; }

  /* ---------- Traffic sources ---------- */

  /**
   * (Re)starts the continuous stream. A new flowId orphans old timers and ACKs.
   * TCP opens with a handshake: data flows only after the SYN is answered.
   */
  restartFlow() {
    this.flowId++;
    this.tcp = { cwnd: 2, ssthresh: 64, inflight: 0, recoverAt: -1, srtt: 60, open: false, tries: 0 };
    if (!this.streaming || !this.src || !this.dst) return;
    if (this.tcpEnabled) this.onSYN({ flow: this.flowId });
    else this.schedule(0, 'EMIT', { flow: this.flowId });
  }

  setRate(mbps) { this.rate = mbps; }

  onEMIT(e) {
    if (e.flow !== this.flowId) return;
    this.emit(0);
    // rate [Mbps] = size / interval, so interval [ms] = Mbit / Mbps * 1000
    this.schedule((PACKET_MBIT / this.rate) * 1000, 'EMIT', { flow: e.flow });
  }

  sendBurst() {
    if (!this.src || !this.dst) return false;
    for (let i = 0; i < BURST_SIZE; i++) this.schedule(i * (PACKET_MBIT / BURST_MBPS) * 1000, 'BURST');
    return true;
  }
  onBURST() { if (this.src && this.dst) this.emit(0); }

  /** Sends one packet of the user's flow. `flow` is non-zero for TCP only. */
  emit(flow, syn = false) {
    const p = this.spawn({ cls: 'user', src: this.src, dst: this.dst, proto: flow ? 'TCP' : 'UDP', syn, flow });
    // Refused by the packet cap: TCP must still hear about it, or it would stall.
    if (!p && flow) this.schedule(this.tcp.srtt, 'LOSS', { p: { flow, syn, born: this.now }, reason: 'overflow' });
  }

  /** Creates a packet and puts it on its first link, unless the cap is reached. */
  spawn({ cls, src, dst, proto, syn = false, flow = 0, ttl = this.ttl }) {
    if (this.packets.size >= (cls === 'attack' ? LIMITS.flood : LIMITS.active)) {
      this.logOnce('cap', 2000, 'warn', `Packet cap reached (${this.packets.size} in flight), extra packets skipped`);
      return null;
    }
    const p = { id: ++this.packetId, cls, src, dst, proto, syn, flow, ttl, born: this.now, prop: 0, link: null, dir: 0, start: 0, wire: false, dead: false, done: false };
    this.packets.add(p);
    this.tally[cls].sent++;
    this.tally[cls].live++;
    if (cls === 'user') this.sentInSample++;
    this.forward(p, src);
    return p;
  }

  /* ---------- Attacks ---------- */

  /**
   * Starts or stops a flood. SYN floods open connections that never complete,
   * UDP floods just burn bandwidth.
   */
  setFlood(host, on, { dst, type = 'SYN', rate = 600 } = {}) {
    if (!on) {
      if (this.floods.delete(host)) this.log('ok', `Flood from ${host} stopped`);
      return;
    }
    if (!this.topo.nodes.has(host) || !this.topo.nodes.has(dst) || host === dst) return;
    const run = ++this.seq;
    this.floods.set(host, { dst, type, rate, run });
    this.log('bad', `${type} flood: ${host} → ${dst} at ${rate} Mbps`);
    this.schedule(0, 'FLOOD', { host, run });
  }

  onFLOOD({ host, run }) {
    const f = this.floods.get(host);
    if (!f || f.run !== run) return;
    this.spawn({ cls: 'attack', src: host, dst: f.dst, proto: f.type === 'SYN' ? 'TCP' : 'UDP', syn: f.type === 'SYN' });
    // Jitter keeps several attackers from sending in lockstep.
    this.schedule((PACKET_MBIT / f.rate) * 1000 * (0.6 + Math.random() * 0.8), 'FLOOD', { host, run });
  }

  /**
   * Misconfigures two routers so that each sends traffic for the destination
   * to the other. Without a TTL these packets would circle for ever.
   */
  setLoop(on) {
    if (!on) {
      if (this.loop) { this.loop = null; this.routesChanged('Routing loop removed'); }
      return true;
    }
    const at = (this.path || []).findIndex((id, i, p) => i < p.length - 1 && this.topo.forwards(id) && this.topo.forwards(p[i + 1]));
    if (at < 0) return false;
    this.loop = { a: this.path[at], b: this.path[at + 1], dst: this.dst };
    this.routesChanged(`Loop injected: ${this.loop.a} and ${this.loop.b} point at each other`);
    return true;
  }

  /** Next hop from a node, including the injected loop. */
  nextHop(id, dst) {
    const l = this.loop;
    if (l && dst === l.dst && (id === l.a || id === l.b)) return id === l.a ? l.b : l.a;
    return this.tables.get(id)?.get(dst)?.next;
  }

  /* ---------- TCP: slow start and congestion avoidance ---------- */

  /** Handshake step 1. A lost SYN is retried with exponential backoff. */
  onSYN({ flow }) {
    if (flow !== this.flowId || this.tcp.open) return;
    this.tcp.inflight = 1;
    this.emit(flow, true);
  }

  /** Sends as many packets as the congestion window allows. */
  tcpSend() {
    if (!this.tcp.open) return;
    const room = Math.floor(Math.min(this.tcp.cwnd, RECEIVER_WINDOW)) - this.tcp.inflight;
    this.tcp.inflight += Math.max(0, room);                // reserve first: a drop may re-enter
    for (let i = 0; i < room; i++) this.emit(this.flowId);
  }

  /**
   * Each ACK grows the window:
   *   slow start (cwnd < ssthresh):  cwnd += 1          doubles every RTT
   *   congestion avoidance:          cwnd += 1 / cwnd   +1 packet every RTT
   */
  onACK({ p }) {
    if (p.flow !== this.flowId) return;
    const t = this.tcp;
    t.inflight--;
    if (p.syn) {                                           // SYN-ACK is back: connection open
      t.open = true;
      this.logOnce('open', 200, 'ok', `TCP handshake done: ${p.src} ⇄ ${p.dst}`);
      return this.tcpSend();
    }
    t.srtt = 0.875 * t.srtt + 0.125 * (this.now - p.born);
    t.cwnd = Math.min(RECEIVER_WINDOW, t.cwnd + (t.cwnd < t.ssthresh ? 1 : 1 / t.cwnd));
    this.tcpSend();
  }

  /**
   * Each loss shrinks it, at most once per window of data:
   *   queue overflow (duplicate ACKs):  ssthresh = cwnd / 2, cwnd = ssthresh
   *   anything else (timeout):          ssthresh = cwnd / 2, cwnd = 1
   */
  onLOSS({ p, reason }) {
    if (p.flow !== this.flowId) return;
    const t = this.tcp;
    t.inflight--;
    if (p.syn) {
      this.schedule(t.srtt * 2 ** Math.min(t.tries++, 4), 'SYN', { flow: p.flow });
      return;
    }
    if (p.born > t.recoverAt) {
      const before = t.cwnd;
      t.recoverAt = this.now;
      if (before > 1) t.ssthresh = Math.max(2, before / 2);
      t.cwnd = reason === 'overflow' ? t.ssthresh : 1;
      if (before > 1) this.log('warn', `TCP ${reason === 'overflow' ? 'loss' : 'timeout'}: cwnd ${Math.round(before)} → ${Math.round(t.cwnd)}`);
    }
    this.tcpSend();
  }

  /* ---------- Forwarding, queueing and drops ---------- */

  /** Looks up the next hop in this node's table and hands over the packet. */
  forward(p, nodeId) {
    if (nodeId === p.dst) return this.deliver(p);
    const next = this.nextHop(nodeId, p.dst);
    const link = next && this.topo.linkBetween(nodeId, next);
    if (!link || !link.up || !(link.bw > 0)) return this.drop(p, 'noroute', { node: nodeId });
    this.enqueue(p, link, link.a === nodeId ? 0 : 1);
  }

  /**
   * DROP-TAIL QUEUE. Packets leave at a fixed service rate:
   *
   *   serialization delay  t_tx = packet size / bandwidth
   *   queueing delay       t_q  = packets ahead * t_tx
   *   one-hop delay        t_q + t_tx + propagation latency
   *
   * When arrivals outpace bandwidth the queue grows by (arrival - service)
   * packets per ms. A packet that finds `buf` packets waiting is dropped:
   *
   *   drop  if  queue.length >= buf
   */
  enqueue(p, link, d) {
    const dir = link.dirs[d];
    p.link = link;
    p.dir = d;
    if (!dir.tx) return this.transmit(p, link, d);
    if (dir.queue.length >= link.buf) {
      dir.dropped++;
      // Log once per overload episode, not once per packet.
      if (this.now - link.lastDropLog > 150) this.log('bad', `Queue full on ${link.a}-${link.b}, dropping packets`);
      link.lastDropLog = this.now;
      return this.drop(p, 'overflow', { link, dir: d, frac: 0.12 });
    }
    dir.queue.push(p);
  }

  transmit(p, link, d) {
    const dir = link.dirs[d];
    dir.tx = p;
    dir.txStart = this.now;
    this.schedule((PACKET_MBIT / link.bw) * 1000, 'TXDONE', { link, d, epoch: dir.epoch });
  }

  onTXDONE({ link, d, epoch }) {
    const dir = link.dirs[d];
    if (epoch !== dir.epoch || !dir.tx) return;            // link was cut meanwhile
    const p = dir.tx;
    dir.busy += this.now - dir.txStart;
    dir.tx = null;
    p.wire = true;
    p.start = this.now;
    p.travel = link.lat;
    if (link.tapped) this.capture(link, p);
    p.prop += link.lat;
    this.schedule(link.lat, 'ARRIVE', { p, node: d === 0 ? link.b : link.a });
    if (dir.queue.length) this.transmit(dir.queue.shift(), link, d);
  }

  onARRIVE({ p, node }) {
    if (p.dead) return;                                    // lost in a link cut
    p.wire = false;
    const n = this.topo.nodes.get(node);
    if (n.type === 'router' && !this.ingress(p, n)) return;
    this.forward(p, node);
  }

  /* ---------- Router ingress: scrubbing, firewall, TTL ---------- */

  /** Returns false if the router discarded the packet. */
  ingress(p, router) {
    const came = { node: router.id, link: p.link, dir: p.dir };
    if (router.scrub && this.scrubs(router, p)) {
      this.drop(p, 'blocked', came);
      return false;
    }
    // A BLOCK or an exceeded LIMIT ends the search. A LIMIT within its rate
    // lets the packet go on to the next rule. Default: allow.
    for (const rule of router.acl) {
      if (!matches(rule, p) || (rule.action === 'LIMIT' && takeToken(rule, p.src, this.now))) continue;
      rule.hits++;
      rule.pending++;
      if (this.now - rule.loggedAt > 200) {
        const what = p.syn ? 'SYN' : p.proto;
        this.log('shield', `[BLOCKED by ${router.id} ACL] ${rule.pending > 1 ? `${rule.pending} x ` : ''}${what} ${p.src} → ${p.dst}`);
        rule.loggedAt = this.now;
        rule.pending = 0;
      }
      this.drop(p, 'blocked', came);
      return false;
    }
    if (p.dst !== router.id && --p.ttl <= 0) {
      this.expire(p, router, came);
      return false;
    }
    return true;
  }

  /**
   * TTL REACHED ZERO. The router discards the packet and tells the sender with
   * ICMP Time Exceeded. ICMP never answers ICMP, and replies are rate limited.
   */
  expire(p, router, came) {
    this.logOnce(`ttl${router.id}`, 200, 'bad', `TTL expired at ${router.id}: ICMP Time Exceeded sent to ${p.src}`);
    this.drop(p, 'ttl', came);
    if (p.proto === 'ICMP' || p.cls === 'attack' || this.now - (this.icmpAt.get(router.id) ?? -1e9) < 15) return;
    this.icmpAt.set(router.id, this.now);
    this.spawn({ cls: 'control', src: router.id, dst: p.src, proto: 'ICMP', ttl: DEFAULT_TTL });
  }

  /**
   * DDOS SCRUBBING. Looks only at behaviour, never at whether the simulator
   * tagged a packet as hostile. For each source it counts, with a 100 ms decay:
   *
   *   SYN packets            suspicious above 12  (a client needs one)
   *   UDP packets            suspicious above 70  (about 350 Mbps)
   *
   * A flagged source stays blocked until it has been quiet for 150 ms.
   */
  scrubs(router, p) {
    if (!p.syn && p.proto !== 'UDP') return false;
    const key = `${router.id}|${p.src}`;
    const s = this.scrubber.get(key) || { score: 0, at: this.now, flagged: false };
    const gap = this.now - s.at;
    s.score = s.score * Math.exp(-gap / 100) + 1;
    if (s.flagged && gap > 150) { s.flagged = false; s.score = 1; }
    s.at = this.now;
    if (!s.flagged && s.score > (p.syn ? 12 : 70)) {
      s.flagged = true;
      this.log('shield', `${router.id} scrubbing: ${p.src} flagged as a ${p.syn ? 'SYN' : 'UDP'} flood source`);
    }
    this.scrubber.set(key, s);
    return s.flagged;
  }

  /** A tap copies what is on the wire: readable without TLS, ciphertext with it. */
  capture(link, p) {
    link.captures.unshift({ id: p.id, src: p.src, dst: p.dst, proto: p.syn ? 'SYN' : p.proto, tls: link.tls, text: payloadOn(p, link) });
    if (link.captures.length > 12) link.captures.pop();
  }

  /* ---------- End of a packet's life ---------- */

  deliver(p) {
    if (p.syn && this.topo.nodes.get(p.dst).type === 'server' && !this.openHalf(p)) {
      this.logOnce(`backlog${p.dst}`, 300, 'bad', `SYN backlog full on ${p.dst}, new connections refused`);
      return this.drop(p, 'overflow', { node: p.dst });
    }
    this.retire(p, 'delivered');
    p.done = true;
    if (p.cls !== 'user') return;
    this.deliveredInSample++;
    this.latencyInSample += this.now - p.born;
    this.latencies.push(this.now - p.born);
    if (this.latencies.length > 100) this.latencies.shift();
    // ACKs are tiny, so the return trip costs propagation delay only.
    if (p.flow) this.schedule(p.prop, 'ACK', { p });
  }

  /** Reserves a half-open slot. Real clients free it after a round trip. */
  openHalf(p) {
    const slots = this.halfOpen(p.dst);
    if (slots.length >= SYN_BACKLOG) return false;
    slots.push(this.now + (p.cls === 'attack' ? HALF_OPEN_MS : 2 * p.prop));
    return true;
  }
  halfOpen(id) {
    const slots = (this.backlog.get(id) || []).filter((t) => t > this.now);
    this.backlog.set(id, slots);
    return slots;
  }

  retire(p, outcome) {
    this.packets.delete(p);
    this.tally[p.cls][outcome]++;
    this.tally[p.cls].live--;
  }

  drop(p, reason, place) {
    p.dead = reason;
    this.retire(p, reason);
    if (p.cls === 'user') this.droppedInSample++;
    this.hooks.onDrop(p, place, reason);
    if (p.flow) this.schedule(this.tcp.srtt, 'LOSS', { p, reason });
  }

  /* ---------- Firewall and link security settings ---------- */

  addRule(router, spec, quick = false) {
    if (router.acl.length >= LIMITS.rules) return null;
    const rule = makeRule(spec, quick);
    router.acl.push(rule);
    this.log('shield', `${router.id} ACL + ${ruleText(rule)}`);
    return rule;
  }
  removeRule(router, rule) {
    router.acl = router.acl.filter((x) => x !== rule);
    this.log('info', `${router.id} ACL - ${ruleText(rule)}`);
  }
  setScrub(router, on) {
    router.scrub = on;
    this.log(on ? 'shield' : 'info', `DDoS scrubbing ${on ? 'on' : 'off'} at ${router.id}`);
  }
  setTls(link, on) {
    link.tls = on;
    this.log(on ? 'ok' : 'warn', `${link.a}-${link.b} is now ${on ? 'encrypted (TLS)' : 'plaintext (HTTP)'}`);
  }
  setTap(link, on) {
    link.tapped = on;
    link.captures = [];
    this.log(on ? 'bad' : 'ok', on ? `${link.a}-${link.b} compromised: an attacker is listening` : `Tap removed from ${link.a}-${link.b}`);
  }

  /* ---------- Topology changes ---------- */

  addNode(type, x, y) {
    const n = this.topo.addNode(type, x, y);
    if (type === 'host' && !this.src) this.src = n.id;
    if (type === 'server' && !this.dst) this.dst = n.id;
    this.computeRoutes(`${n.id} added`);
    this.restartIfIdle();
    return n;
  }

  addLink(a, b, bw, lat, buf) {
    const l = this.topo.addLink(a, b, bw, lat, buf);
    if (l) this.computeRoutes(`Link ${a}-${b} added`);
    return l;
  }

  setLinkUp(link, up) {
    if (link.up === up) return;
    const stranded = up ? [] : this.takeDown(link);
    link.up = up;
    this.computeRoutes(`Link ${link.a}-${link.b} ${up ? 'restored' : 'cut'}`);
    stranded.forEach(([p, node]) => this.forward(p, node));
  }

  updateLink(link, field, value) {
    if (link[field] === value) return;
    link[field] = value;
    const name = `${link.a}-${link.b}`;
    if (field === 'lat') this.computeRoutes(`${name} latency set to ${value} ms`);
    else this.log('info', field === 'bw' ? `${name} bandwidth set to ${fmtBw(value)}` : `${name} buffer set to ${value} packets`);
  }

  removeLink(link, reason) {
    const stranded = this.takeDown(link);
    this.topo.links.delete(link.id);
    this.computeRoutes(reason || `Link ${link.a}-${link.b} deleted`);
    stranded.forEach(([p, node]) => this.forward(p, node));
  }

  removeNode(id) {
    const stranded = [];
    for (const l of this.topo.linksOf(id)) {
      stranded.push(...this.takeDown(l));
      this.topo.links.delete(l.id);
    }
    this.topo.nodes.delete(id);
    this.tables.delete(id);
    // Floods and firewall rules that name this node go with it.
    for (const [host, f] of [...this.floods]) if (host === id || f.dst === id) this.setFlood(host, false);
    for (const n of this.topo.nodes.values()) n.acl = n.acl.filter((x) => x.src !== id && x.dst !== id);
    const lostEnd = id === this.src || id === this.dst;
    if (id === this.src) this.src = null;
    if (id === this.dst) this.dst = null;
    this.computeRoutes(`${id} deleted`);
    for (const [p, node] of stranded) {
      if (this.topo.nodes.has(node)) this.forward(p, node);
      else this.drop(p, 'cut', {});
    }
    if (lostEnd) this.restartFlow();
  }

  /**
   * Empties a failing link. Packets on the wire or in the transmitter are lost.
   * Packets still buffered survive and are returned for re-routing.
   */
  takeDown(link) {
    const stranded = [];
    link.dirs.forEach((dir, d) => {
      const from = d === 0 ? link.a : link.b;
      stranded.push(...dir.queue.map((p) => [p, from]));
      if (dir.tx) this.drop(dir.tx, 'cut', { link, dir: d, frac: 0 });
      Object.assign(dir, { queue: [], tx: null, util: 0, busy: 0, epoch: dir.epoch + 1 });
    });
    for (const p of [...this.packets]) {
      if (p.wire && p.link === link) this.drop(p, 'cut', { link, dir: p.dir, frac: (this.now - p.start) / p.travel });
    }
    link.hot = false;
    return stranded;
  }

  setEndpoints(src, dst) {
    this.src = src;
    this.dst = dst;
    if (this.loop && this.loop.dst !== dst) this.loop = null;
    this.routesChanged(src && dst ? `Flow set to ${src} → ${dst}` : undefined);
    this.restartFlow();
  }
  restartIfIdle() { if (this.src && this.dst && !this.tcp.inflight) this.restartFlow(); }

  setAlgorithm(name) {
    if (this.algorithm === name) return;
    this.algorithm = name;
    this.computeRoutes(name === 'dijkstra' ? 'Dijkstra selected' : 'Bellman-Ford selected');
  }

  /* ---------- Route installation ---------- */

  /**
   * Called on every topology or cost change.
   * Dijkstra tables are replaced at once. Bellman-Ford installs round 1 now and
   * one more round every DV_ROUND_MS, so packets see half-converged tables.
   * `settled` skips straight to the last round (used on load and reset).
   */
  computeRoutes(reason, settled = false) {
    if (this.loop && !this.topo.linkBetween(this.loop.a, this.loop.b)?.up) this.loop = null;
    if (this.algorithm === 'dijkstra') {
      this.dv = null;
      this.tables = new Map([...this.topo.nodes.keys()].map((id) => [id, dijkstra(this.topo, id)]));
      this.routesChanged(reason);
      return;
    }
    const rounds = bellmanFord(this.topo);
    this.dv = { rounds, k: settled ? rounds.length - 2 : 0, reason, run: (this.dv?.run || 0) + 1 };
    if (reason && rounds.length > 2) this.log('info', `${reason}, exchanging distance vectors`);
    this.onDV({ run: this.dv.run });
  }

  onDV({ run }) {
    const dv = this.dv;
    if (!dv || dv.run !== run) return;                     // superseded by a newer change
    const last = dv.rounds.length - 1;
    dv.k = Math.min(dv.k + 1, last);
    dv.at = this.now;
    const next = new Map();
    for (const [id, table] of dv.rounds[dv.k]) {
      const merged = new Map(table);
      if (dv.k < last) {
        // Until news arrives, a node keeps an old route whose first link still works.
        for (const [dest, old] of this.tables.get(id) || []) {
          if (!merged.has(dest) && this.topo.nodes.has(dest) && this.topo.linkBetween(id, old.next)?.up) merged.set(dest, old);
        }
      }
      next.set(id, merged);
    }
    this.tables = next;
    if (dv.k < last) {
      this.path = this.tracePath();
      this.schedule(DV_ROUND_MS, 'DV', { run });
    } else {
      this.routesChanged(dv.reason && (last > 1 ? `Converged in ${last} rounds` : dv.reason));
    }
  }

  /** Follows next hops from source to destination. Null if unreachable. */
  tracePath() {
    if (!this.src || !this.dst || this.src === this.dst) return null;
    const path = [this.src];
    for (let at = this.src; at !== this.dst;) {
      const next = this.nextHop(at, this.dst);
      if (!next || path.includes(next)) return null;
      path.push(at = next);
    }
    return path;
  }

  routesChanged(reason) {
    const before = this.settledPath;
    this.path = this.tracePath();
    this.settledPath = this.path ? this.path.join('-') : '';
    if (!reason) return;
    if (before === this.settledPath) this.log('info', reason);
    else if (!this.path) {
      const why = this.loop ? `Routing loop for ${this.dst}` : this.src && this.dst ? `No route to ${this.dst}` : 'Flow stopped';
      this.log('bad', `${reason} → ${why}`);
      if (!this.loop && this.src && this.dst) this.hooks.onAlert('bad', `${this.dst} is unreachable from ${this.src}. Restore or add a link.`);
    }
    else this.log('ok', `${reason} → Routed ${this.path.length > 2 ? `via ${this.path.slice(1, -1).join('-')}` : 'directly'}`);
  }

  /* ---------- Sampling ---------- */

  /**
   * Utilization of a link direction = busy time / elapsed time, smoothed:
   *   U = 0.8 * U + 0.2 * (busy_ms / SAMPLE_MS)
   */
  onSAMPLE() {
    for (const l of this.topo.links.values()) {
      for (const dir of l.dirs) {
        if (dir.tx) { dir.busy += this.now - dir.txStart; dir.txStart = this.now; }
        dir.util = 0.8 * dir.util + 0.2 * Math.min(1, dir.busy / SAMPLE_MS);
        dir.busy = 0;
      }
      const u = linkUtil(l);
      if (!l.hot && u > UTIL_RED) { l.hot = true; this.log('warn', `Link ${l.a}-${l.b} congested (${Math.round(u * 100)}%)`); }
      else if (l.hot && u < 0.6) l.hot = false;
    }
    // Throughput is averaged over the last 8 samples to smooth packet granularity.
    this.window.push([this.sentInSample, this.deliveredInSample, this.droppedInSample, this.latencyInSample]);
    if (this.window.length > 8) this.window.shift();
    this.sentInSample = this.deliveredInSample = this.droppedInSample = this.latencyInSample = 0;
    const [sent, delivered, dropped, latency] = [0, 1, 2, 3].map((i) => this.window.reduce((sum, w) => sum + w[i], 0));
    const mbps = (n) => (n * PACKET_MBIT * 1000) / (this.window.length * SAMPLE_MS);
    const tcp = this.tcpEnabled && this.streaming;
    this.history.push({
      t: this.now,
      offered: mbps(sent),
      delivered: mbps(delivered),
      load: this.capacity ? Math.min(100, (mbps(delivered) / this.capacity) * 100) : 0,
      loss: delivered + dropped ? (dropped / (delivered + dropped)) * 100 : 0,
      latency: delivered ? latency / delivered : null,
      cwnd: tcp ? this.tcp.cwnd : null,
      ssthresh: tcp ? this.tcp.ssthresh : null,
    });
    if (this.history.length > HISTORY) this.history.shift();
    this.schedule(SAMPLE_MS, 'SAMPLE');
  }
}

/** A full-duplex link is shown at the load of its busier direction. */
const linkUtil = (l) => Math.max(l.dirs[0].util, l.dirs[1].util);

/* ---------- Preset topologies ---------- */

const PRESETS = {
  mesh: {
    name: 'Global Mesh Topology', src: 'PC1', dst: 'Server1', tcp: true,
    nodes: [['host', .03, .55], ['router', .5, .02, 'R1'], ['router', .27, .42, 'R2'], ['router', .73, .42, 'R3'], ['router', .5, .97, 'R4'], ['server', .97, .55]],
    links: [['PC1', 'R2', 1000, 5], ['R2', 'R1', 1000, 10], ['R1', 'R3', 1000, 15], ['R2', 'R3', 100, 50], ['R2', 'R4', 1000, 10], ['R4', 'R3', 200, 10], ['R3', 'Server1', 1000, 5]],
  },
  // Two racks share one thin interconnect, with a fast but slower-latency detour.
  datacenter: {
    name: 'Data Center', src: 'PC1', dst: 'Server1', tcp: false, rate: 240,
    nodes: [['host', .03, .3], ['host', .1, .92], ['router', .3, .38], ['router', .7, .38], ['router', .5, .97], ['server', .97, .32], ['server', .9, .92]],
    links: [['PC1', 'R1', 1000, 5], ['PC2', 'R1', 1000, 5], ['R1', 'R2', 150, 20], ['R1', 'R3', 1000, 25], ['R3', 'R2', 1000, 25], ['R2', 'Server1', 1000, 5], ['R2', 'Server2', 1000, 5]],
  },
  ring: {
    name: 'Ring Network', src: 'PC1', dst: 'Server1', tcp: true,
    nodes: [['host', .01, .5], ['router', .23, .48], ['router', .38, .06], ['router', .62, .06], ['router', .77, .48], ['router', .63, .97], ['router', .37, .97], ['server', .99, .5]],
    links: [['PC1', 'R1', 1000, 4], ['R1', 'R2', 400, 10], ['R2', 'R3', 200, 10], ['R3', 'R4', 400, 10], ['R4', 'R5', 400, 12], ['R5', 'R6', 150, 12], ['R6', 'R1', 400, 12], ['R4', 'Server1', 1000, 4]],
  },
};

/**
 * Read-only security walkthroughs, shareable as index.html#scenario=<key>.
 * Each step ticks itself off once its test has passed.
 */
const SCENARIOS = {
  ddos: {
    name: 'Mitigating a DDoS Flood', src: 'PC1', dst: 'Server1', tcp: false, rate: 120,
    nodes: [['host', .03, .56], ['host', .2, .84, 'Bot1'], ['host', .74, .84, 'Bot2'], ['router', .47, .42, 'R1'], ['router', .47, .82, 'R2'], ['router', .73, .42, 'R3'], ['server', .97, .5]],
    links: [['PC1', 'R1', 1000, 5], ['Bot1', 'R2', 1000, 5], ['Bot2', 'R2', 1000, 5], ['R1', 'R3', 1000, 10], ['R2', 'R3', 1000, 10], ['R3', 'Server1', 200, 10]],
    select: 'R2',
    steps: [
      ['Click Launch Flood', (s) => s.floods.size > 0],
      ['Watch PC1 lose packets at R3', (s) => s.floods.size > 0 && s.history.slice(-6).every((h) => h.loss > 40)],
      ['Turn on DDoS Scrubbing at R2', (s) => s.floods.size > 0 && s.tally.attack.blocked > 20],
      ['See delivery recover mid-flood', (s) => s.floods.size > 0 && s.tally.attack.blocked > 20 && s.history.slice(-10).every((h) => h.loss < 5)],
    ],
  },
  tls: {
    name: 'Securing an Unencrypted Link', src: 'PC1', dst: 'Server1', tcp: false, rate: 60,
    nodes: [['host', .04, .62], ['router', .32, .6], ['router', .7, .6], ['router', .51, 1], ['server', .97, .62]],
    links: [['PC1', 'R1', 1000, 12], ['R1', 'R2', 300, 40, { tls: false, tapped: true }], ['R1', 'R3', 1000, 30], ['R3', 'R2', 1000, 30], ['R2', 'Server1', 1000, 12]],
    steps: [
      ['Click the R1-R2 label', (s, ui) => ui.selectedLink()?.tapped],
      ['Click a moving packet to inspect it', (s, ui) => !!ui.card],
      ['Turn on Encrypted (TLS) for R1-R2', (s) => s.topo.linkBetween('R1', 'R2').tls],
      ['See the capture turn to ciphertext', (s, ui) => ui.selectedLink()?.captures[0]?.tls],
    ],
  },
};

function buildPreset(preset) {
  const t = new Topology();
  for (const [type, x, y, id] of preset.nodes) t.addNode(type, x, y, id);
  for (const [a, b, bw, lat, security] of preset.links) Object.assign(t.addLink(a, b, bw, lat, 12), security);
  return t;
}

/* ==========================================================================
   5. SCENERY
   Static artwork, painted once per size: the night Earth, the page chrome
   (neon panel frames, header planet, stars) and the stage backdrop.
   ========================================================================== */

/** Sizes a canvas for the current devicePixelRatio. Returns true if it changed. */
function fitCanvas(canvas) {
  const dpr = window.devicePixelRatio || 1;
  const w = Math.round(canvas.clientWidth * dpr), h = Math.round(canvas.clientHeight * dpr);
  if (canvas.width === w && canvas.height === h) return false;
  canvas.width = w;
  canvas.height = h;
  return true;
}

const FONT = '"Roboto", "Segoe UI", "Helvetica Neue", Arial, system-ui, sans-serif';
const rem = () => parseFloat(getComputedStyle(document.documentElement).fontSize);

/** Repeatable pseudo-random numbers, so the sky is the same on every resize. */
function randomSource(seed) {
  return () => (seed = (seed * 16807) % 2147483647) / 2147483647;
}

/**
 * World land mask from Natural Earth 1:110m (public domain), one bit per
 * 1.5 degree cell, 240 x 100 cells from 85N to 65S, base64 encoded.
 */
const LAND_W = 240, LAND_H = 100;
const LAND = (() => {
  const bytes = atob('AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//AB//8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA//8/////8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP//D/////AAAbfAAAAAAAPgAAAAAAAAAAAAAAAACxP5/////+AAAPoAAAAAAAAYAAAAAAAAAAAAAAHAAe/wf////8AAAAAAAAAMAAAeAAAAAAAAAAAAAAA/hr/gAH///+AAAAAAAAOAAB//8AAfYAAAAAAAAAfgAPIgAB///8AAAAAAAAwAA///4AACAAAAAAAAAA9/z4/cAB///wAAAAAAABgDi/////wH4AAAAAPgAAB/4O//gA///oAAAADwAAwPf////////8AAAB//9/+f83HH4AP//gAAAA/+AADnf/////////8+wD/////29/vF+A//wAAAAD//5n//v////////////G////////4B7g//AIQAAH/+b///////////////GHf///////2P8Af4APwAAfz+3///////////////Ax////////AA+APwAAAAB/v////////////////+AH///////8APAAHwAAAAH/P///////////////fwAH/Z/////4APwAAgAAAAH/Gf/////////////g9AAAvAD////8APzAAAAAAADeD////////////8ADAAAANAAf///9AH/gAAAAAOAuL////////////4APgAAAwAAP////4H/wAAAAAOB0P////////////gAPAAAAAAAH////+f/8AAAAAzAr/////////////gAOAAAAAAAD////+P/+AAAAA3n///////////////AMAAAAAAAB///////6AAAAAHv//////////////9AIAAAAAAAB//////5GAAAAAA///////////////9AAAAAAAAAAP/////+HgAAAAH///////////////4AAAAAAAAAAf/////+QgAAAAB/////9/////////xAAAAAAAAAAf/////9gAAAAAB/3/z/z/////////gAAAAAAAAAAf/////iAAAAAAB+b/gPz/////////DgAAAAAAAAAf/////gAAAAAA/wMfgDx////////4FAAAAAAAAAAf////+AAAAAAA/BHdf/5////////wEAAAAAAAAAAf////8AAAAAAA/AAM//5///////kgGAAAAAAAAAAP////8AAAAAAA/AMI//4///////owMAAAAAAAAAAH////4AAAAAAAI/gAC/////////4wcAAAAAAAAAAD////4AAAAAAAP/gAA/////////wj4AAAAAAAAAAA////gAAAAAAA//gAB/////////wOAAAAAAAAAAAAv///AAAAAAAA//8eB/////////4EAAAAAAAAAAAAX//HAAAAAAAA//////////////4AAAAAAAAAAAAAH/wBAAAAAAAB//////z///////4AAAAAAAAAAAAAL/gBgAAAAAAH////8/5///////wAAAAAAAAAAAAAF/gAgAAAAAAP////+/4f//////wAAAAAAAAAAAAAC/gAAAAAAAAP/////f+wH/////oAAAAAAAAAAAAAAfgDgAAAAAAf/////P/8D//f/+IAAAAAAAAAAAAAAPgwIAAAAAAf/////v/4B/8f/QAAAAAAAAACAAAAAPwwBgAAAAAf/////n/wAf4P+QAAAAAAAAAAAAAAAH/gLkAAAAAf/////j/wAfwH+AMAAAAAAAAAAAAAAB/gAAAAAAAf/////z/AAfgH/AMAAAAAAAAAAAAAAAD8AAAAAAAf/////58AAeAB/gIAAAAAAAAAAAAAAAA8AAAAAAAf/////9wAAOAB/gGAAAAAAAAAAAAAAAAMAAAAAAAf/////+AAAOAAvgBAAAAAAAAAAAAAAAAED4AAAAAP/////+cAAGAAHAWAAAAAAAAAAAAAAAACXfgAAAAH//////8AAHAACAAAAAAAAAAAAAAAAAAAv/4AAAAH//////4AABAAgAHAAAAAAAAAAAAAAAAAP/8AAAAB/3////4AABAAQABAAAAAAAAAAAAAAAAAP//gAAAAwD////wAAAACYDgAAAAAAAAAAAAAAAAAP//wAAAAAA////gAAAABIHAAAAAAAAAAAAAAAAAAP//4AAAAAA////AAAAAAwPgAAAAAAAAAAAAAAAAAf//wAAAAAA///+AAAAAA4fAAAAAAAAAAAAAAAAAA////AAAAAA///8AAAAAAcfMGAAAAAAAAAAAAAAAAf///wAAAAAf//4AAAAAAOfQDcCAAAAAAAAAAAAAA////+AAAAAP//wAAAAAAOAEA/hAAAAAAAAAAAAAA/////gAAAAP//wAAAAAACAAAP2AAAAAAAAAAAAAAf////gAAAAH//wAAAAAAB4AAPwAAAAAAAAAAAAAAf////gAAAAH//wAAAAAAAApgDIAAAAAAAAAAAAAAP////AAAAAH//4AAAAAAAACAAEAAAAAAAAAAAAAAP///+AAAAAH//4AAAAAAAAACAAAAAAAAAAAAAAAAH///8AAAAAP//4IAAAAAAAAHjAAAAAAAAAAAAAAAH///8AAAAAP//4IAAAAAAABvDgAAAAAAAAAAAAAAB///8AAAAAP//44AAAAAAAD/zgAEAAAAAAAAAAAAA///8AAAAAP//h4AAAAAAAD//gAACAAAAAAAAAAAAf//8AAAAAP//A4AAAAAAAH//wAAAAAAAAAAAAAAAf//4AAAAAH/+BwAAAAAAA///4AAAAAAAAAAAAAAAf//wAAAAAD//BwAAAAAAD///8AAAAAAAAAAAAAAAf//AAAAAAD//BwAAAAAAD///+AAAAAAAAAAAAAAAf/8AAAAAAD/8AgAAAAAAD////AAAAAAAAAAAAAAAf/8AAAAAAD/8AAAAAAAAD////AAAAAAAAAAAAAAAf/8AAAAAAB/8AAAAAAAAD////AAAAAAAAAAAAAAA//4AAAAAAB/4AAAAAAAAB////AAAAAAAAAAAAAAA//wAAAAAAA/wAAAAAAAAB////AAAAAAAAAAAAAAA//gAAAAAAA/gAAAAAAAAB+B/+AAAAAAAAAAAAAAA//AAAAAAAAwAAAAAAAAABwAv+AAAAAAAAAAAAAAA/8AAAAAAAAAAAAAAAAAAAAAH8AAAAAAAAAAAAAAB/8AAAAAAAAAAAAAAAAAAAAAH8AAIAAAAAAAAAAAB/wAAAAAAAAAAAAAAAAAAAAAAQAAOAAAAAAAAAAAB/AAAAAAAAAAAAAAAAAAAAAAAAAAEAAAAAAAAAAAB+AAAAAAAAAAAAAAAAAAAAAAAYAAwAAAAAAAAAAAB+AAAAAAAAAAAAAAAAAAAAAAAQABgAAAAAAAAAAAD8AAAAAAAAAAAAAAAAAAAAAAAAADAAAAAAAAAAAAD4AAAAAAAAAAAAAAAAAAAAAAAAAGAAAAAAAAAAAAD8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD4AAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAADwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADwQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAYAAAAAAAAAAAAAAAAAAAAAAAAAA');
  return Uint8Array.from({ length: LAND_W * LAND_H }, (_, i) => (bytes.charCodeAt(i >> 3) >> (7 - (i & 7))) & 1);
})();

/** Land coverage 0..1 at a position, interpolated between mask cells. */
function landAt(lon, lat) {
  const x = (lon + 540) % 360 / 1.5 - .5, y = (85 - lat) / 1.5 - .5;
  const x0 = Math.floor(x), y0 = Math.floor(y), fx = x - x0, fy = y - y0;
  const at = (i, j) => (j < 0 ? 0 : j >= LAND_H ? 1 : LAND[j * LAND_W + (i + LAND_W) % LAND_W]);
  return (at(x0, y0) * (1 - fx) + at(x0 + 1, y0) * fx) * (1 - fy) + (at(x0, y0 + 1) * (1 - fx) + at(x0 + 1, y0 + 1) * fx) * fy;
}

/** Large cities as [lon, lat, weight]. They seed the night lights. */
const CITIES = [
  [-74, 41, 3], [-87, 42, 2], [-84, 34, 2], [-96, 32, 2], [-118, 34, 2], [-122, 38, 1], [-80, 26, 1], [-79, 44, 1], [-99, 19, 2], [-74, 5, 1], [-77, -12, 1], [-46, -23, 3], [-58, -34, 2], [-38, -12, 1], [-70, -33, 1],
  [0, 51, 3], [2, 48, 2], [7, 51, 3], [13, 52, 2], [9, 45, 2], [-3, 40, 1], [12, 42, 1], [21, 52, 1], [30, 50, 1], [37, 56, 2], [29, 41, 2], [23, 38, 1], [31, 30, 3], [31, 27, 2], [35, 32, 2], [3, 6, 2], [7, 9, 1], [-6, 34, 1], [10, 36, 1], [28, -26, 2], [18, -34, 1], [37, -1, 1], [39, 9, 1],
  [47, 25, 2], [51, 35, 2], [55, 25, 2], [44, 33, 1], [67, 25, 2], [74, 31, 3], [77, 28.5, 4], [80, 27, 3], [73, 19, 3], [72.5, 23, 2], [78, 17, 2], [77.5, 13, 3], [80, 13, 2], [88, 23, 3], [90, 24, 3], [85, 26, 2], [80, 7, 1], [69, 41, 1],
  [100, 14, 2], [104, 1.5, 2], [107, -6, 3], [112, -7, 2], [106, 11, 2], [106, 21, 2], [121, 14, 2], [114, 23, 4], [121, 31, 4], [116, 40, 3], [104, 30, 2], [113, 34, 3], [127, 37, 3], [139, 36, 4], [135, 35, 3], [151, -34, 2], [145, -38, 1], [153, -27, 1],
];

/** Orthographic night-side Earth, centred on (lon0, lat0), as a canvas. */
function paintEarth(size, lon0, lat0) {
  const cv = document.createElement('canvas');
  cv.width = cv.height = size;
  const c = cv.getContext('2d'), r = size / 2, rad = Math.PI / 180;
  const img = c.createImageData(size, size), px = img.data;
  const sin0 = Math.sin(lat0 * rad), cos0 = Math.cos(lat0 * rad);
  const rnd = randomSource(11);

  for (let j = 0, o = 0; j < size; j++) {
    for (let i = 0; i < size; i++, o += 4) {
      const x = (i + .5 - r) / r, y = (r - j - .5) / r, d = x * x + y * y;
      if (d >= 1) continue;
      const z = Math.sqrt(1 - d);
      const lat = Math.asin(y * cos0 + z * sin0) / rad;
      const lon = lon0 + Math.atan2(x, z * cos0 - y * sin0) / rad;
      const land = landAt(lon, lat), coast = Math.max(0, 1 - Math.abs(land - .5) * 5);
      const t = clamp((land - .4) * 5, 0, 1);
      const rim = Math.pow(1 - z, 2.6), light = .45 + .55 * z * (0.75 + y * .35);
      const grain = .9 + .2 * rnd();
      px[o] = (4 + 13 * t * grain + 26 * coast) * light + 30 * rim;
      px[o + 1] = (12 + 34 * t * grain + 62 * coast) * light + 125 * rim;
      px[o + 2] = (34 + 50 * t * grain + 105 * coast) * light + 255 * rim;
      px[o + 3] = 255 * clamp((1 - Math.sqrt(d)) * r, 0, 1);
    }
  }
  c.putImageData(img, 0, 0);

  c.globalCompositeOperation = 'lighter';
  const dot = size / 420;
  const light = (lon, lat, a, s) => {
    const l = (lon - lon0) * rad, p = lat * rad;
    const z = Math.sin(p) * sin0 + Math.cos(p) * cos0 * Math.cos(l);
    if (z < .12 || landAt(lon, lat) < .45) return;
    const x = r + r * Math.cos(p) * Math.sin(l), y = r - r * (Math.sin(p) * cos0 - Math.cos(p) * sin0 * Math.cos(l));
    c.fillStyle = `rgba(255,${150 + rnd() * 60 | 0},70,${a * Math.min(1, z * 1.6)})`;
    c.fillRect(x, y, s * dot, s * dot);
  };
  for (const [lon, lat, w] of CITIES) {
    const g = () => (rnd() + rnd() + rnd() - 1.5) * 2;
    for (let i = 0; i < w * 45; i++) light(lon + g() * (2 + w * 1.6), lat + g() * (1.6 + w * 1.2), .25 + rnd() * .6, .7 + rnd() * .6);
    for (let i = 0; i < w * 6; i++) light(lon + g() * .8, lat + g() * .6, .8, 1.6);
  }
  for (let i = 0; i < 1500; i++) light(rnd() * 360 - 180, rnd() * 100 - 38, .12 + rnd() * .3, .8);
  return cv;
}

function stars(c, w, h, count, rnd) {
  for (let i = 0; i < count; i++) {
    const s = rnd() < .08 ? 1.9 : 1;
    c.fillStyle = `rgba(${170 + rnd() * 80 | 0},210,255,${.12 + rnd() * .6})`;
    c.fillRect(rnd() * w, rnd() * h, s, s);
  }
}

/** Strokes the current path as a neon tube: wide glow, bright line, hot core. */
function neon(c, style, width, glow, dpr) {
  c.save();
  c.strokeStyle = style;
  c.shadowColor = typeof style === 'string' ? style : c.neonShadow;
  c.shadowBlur = glow * dpr;
  c.lineWidth = width * 1.6; c.globalAlpha = .5; c.stroke();
  c.lineWidth = width; c.globalAlpha = 1; c.stroke();
  c.shadowBlur = 0;
  c.strokeStyle = '#fff'; c.lineWidth = width * .35; c.globalAlpha = .45; c.stroke();
  c.restore();
}

/** Left-to-right frame colours for each data-frame value. */
const FRAMES = {
  orange: ['#ff8f1a', '#ff8f1a', '#2a86ff'],
  blue: ['#2a86ff', '#2fb4ff', '#2a6bff'],
  violet: ['#7a3cff', '#b14bff', '#ff9a1f'],
  violet2: ['#2a86ff', '#3d6bff', '#a24bff'],
  mix: ['#ff8f1a', '#2a86ff', '#a24bff'],
  stage: ['#ff8f1a', '#2a9dff', '#a24bff'],
};

/** Paints page background, header planet and every [data-frame] outline. */
function paintChrome(canvas, app) {
  fitCanvas(canvas);
  const dpr = window.devicePixelRatio || 1, c = canvas.getContext('2d');
  const w = canvas.clientWidth, h = canvas.clientHeight, u = rem(), base = app.getBoundingClientRect();
  const box = (el) => { const b = el.getBoundingClientRect(); return { x: b.left - base.left, y: b.top - base.top, w: b.width, h: b.height }; };
  c.setTransform(dpr, 0, 0, dpr, 0, 0);
  c.fillStyle = '#02040b'; c.fillRect(0, 0, w, h);
  for (const [x, y, r, col] of [[0, h * .45, w * .3, 'rgba(255,120,10,.2)'], [w, h * .4, w * .32, 'rgba(120,40,255,.24)'], [w * .5, h, w * .4, 'rgba(20,90,255,.2)']]) {
    const g = c.createRadialGradient(x, y, 0, x, y, r);
    g.addColorStop(0, col); g.addColorStop(1, 'rgba(0,0,0,0)');
    c.fillStyle = g; c.fillRect(0, 0, w, h);
  }
  const rnd = randomSource(5);
  const bar = box(app.querySelector('.toolbar'));
  stars(c, w, bar.y, 150, rnd);

  // Header planet: only its northern limb rises above the toolbar.
  if (w > 1240) {
    const r = w * .23, cx = w * .7, cy = u * 1.3 + r;
    c.save();
    c.beginPath(); c.rect(0, 0, w, bar.y - 2); c.clip();
    const g = c.createRadialGradient(cx, cy, r * .97, cx, cy, r * 1.1);
    g.addColorStop(0, 'rgba(50,150,255,.75)'); g.addColorStop(.35, 'rgba(30,100,255,.25)'); g.addColorStop(1, 'rgba(20,60,255,0)');
    c.fillStyle = g; c.fillRect(0, 0, w, bar.y);
    c.drawImage(paintEarth(Math.round(Math.min(1100, 2 * r * dpr)), 12, 14), cx - r, cy - r, 2 * r, 2 * r);
    c.beginPath(); c.arc(cx, cy, r, Math.PI, 2 * Math.PI);
    c.neonShadow = '#2a9dff'; neon(c, '#5cc4ff', 1.6, 16, dpr);
    c.restore();
    // Angled divider between the brand and the tagline.
    const x = w * .29, y = bar.y - u * .55, g2 = c.createLinearGradient(x, 0, w * .56, 0);
    g2.addColorStop(0, '#ff9a1f'); g2.addColorStop(.5, '#ff9a1f'); g2.addColorStop(1, 'rgba(42,134,255,0)');
    c.beginPath(); c.moveTo(x - u, 0); c.lineTo(x + u * 1.2, y); c.lineTo(w * .56, y);
    c.neonShadow = '#ff8a00'; neon(c, g2, 1.3, 10, dpr);
  }

  // Conduits along the page edges.
  const work = box(app.querySelector('.workspace'));
  if (w > 1100) {
    for (const [side, col] of [[0, '#ff8f1a'], [1, '#9a4bff']]) {
      const X = (v) => (side ? w - v : v), y0 = bar.y + bar.h * .5, y1 = work.y + work.h, n = u * .45;
      c.beginPath();
      c.moveTo(X(n), y0); c.lineTo(X(n), y0 + (y1 - y0) * .2); c.lineTo(X(n * 2), y0 + (y1 - y0) * .2 + n); c.lineTo(X(n * 2), y0 + (y1 - y0) * .5);
      c.lineTo(X(n), y0 + (y1 - y0) * .5 + n); c.lineTo(X(n), y1 - u * 2); c.lineTo(X(u * 2), h - u * .5); c.lineTo(X(w * .16), h - u * .5);
      neon(c, col, 1.4, 14, dpr);
    }
  }

  for (const el of app.querySelectorAll('[data-frame]')) {
    if (!el.offsetWidth) continue;
    const b = box(el), k = u * .85, x0 = b.x + 1, y0 = b.y + 1, x1 = b.x + b.w - 1, y1 = b.y + b.h - 1;
    const shape = (i, cut) => {
      c.beginPath();
      c.moveTo(x0 + i + cut, y0 + i); c.lineTo(x1 - i - cut, y0 + i); c.lineTo(x1 - i, y0 + i + cut); c.lineTo(x1 - i, y1 - i - cut);
      c.lineTo(x1 - i - cut, y1 - i); c.lineTo(x0 + i + cut, y1 - i); c.lineTo(x0 + i, y1 - i - cut); c.lineTo(x0 + i, y0 + i + cut); c.closePath();
    };
    const cols = FRAMES[el.dataset.frame];
    const g = c.createLinearGradient(x0, y0, x1, y0 + b.h * .3);
    g.addColorStop(0, cols[0]); g.addColorStop(.35, cols[1]); g.addColorStop(1, cols[2]);
    const fill = c.createLinearGradient(0, y0, 0, y1);
    fill.addColorStop(0, '#091227'); fill.addColorStop(1, '#03060f');
    shape(0, k); c.fillStyle = fill; c.fill();
    // Glow: stacked translucent strokes, so the gradient carries into the halo.
    shape(0, k); c.strokeStyle = g; c.lineJoin = 'round';
    for (let i = 9; i > 0; i--) { c.lineWidth = i * i * .42; c.globalAlpha = .075; c.stroke(); }
    c.globalAlpha = 1; c.lineWidth = 1.8; c.stroke();
    c.strokeStyle = '#fff'; c.globalAlpha = .35; c.lineWidth = .6; c.stroke();
    shape(4, k * .85); c.strokeStyle = g; c.globalAlpha = .25; c.lineWidth = 1; c.stroke(); c.globalAlpha = 1;
    // Heavier strokes on two opposite corners.
    c.lineCap = 'round'; c.lineWidth = 3;
    c.strokeStyle = cols[0]; c.beginPath(); c.moveTo(x0, y0 + k * 1.7); c.lineTo(x0, y0 + k); c.lineTo(x0 + k, y0); c.lineTo(x0 + k * 1.7, y0); c.stroke();
    c.strokeStyle = cols[2]; c.beginPath(); c.moveTo(x1, y1 - k * 1.7); c.lineTo(x1, y1 - k); c.lineTo(x1 - k, y1); c.lineTo(x1 - k * 1.7, y1); c.stroke();
  }
}

/* ==========================================================================
   6. RENDERER
   Reads simulation state and draws it. Never changes the simulation.
   ========================================================================== */

const packetColor = (p) => (p.cls === 'attack' ? COLOR.red : p.proto === 'TCP' ? '#c98bff' : p.proto === 'UDP' ? '#4fd8ff' : COLOR.gold);

class Renderer {
  constructor(canvas, sim) {
    this.canvas = canvas;
    this.ctx = canvas.getContext('2d');
    this.sim = sim;
    this.effects = [];      // lost and bounced packets, fading out
    this.shields = new Map(); // router -> time of its last block
    this.sprites = new Map();
    this.reserved = [];     // overlay boxes that link labels should avoid
    this.time = 0;          // animation clock (ms), stops while paused
    this.view = { selected: null, hover: null, draft: null, packet: null };
  }

  /* ---------- Geometry ---------- */

  /** Derives node scale and margins that keep nodes clear of the overlays. */
  measure() {
    this.w = this.canvas.clientWidth;
    this.h = this.canvas.clientHeight;
    const u = rem();
    this.k = clamp(Math.min(this.h / 540, this.w / 950), .7, 1.5);
    this.margin = { x: 66 * this.k, top: 66 * this.k + 6, bottom: 5.2 * u + 34 * this.k };
  }
  toPx(n) {
    const m = this.margin;
    return { x: m.x + n.x * (this.w - 2 * m.x), y: m.top + n.y * (this.h - m.top - m.bottom) };
  }
  toUnit(px, py) {
    const m = this.margin;
    return { x: clamp((px - m.x) / (this.w - 2 * m.x), 0, 1), y: clamp((py - m.top) / (this.h - m.top - m.bottom), 0, 1) };
  }
  ends(link) { return [this.toPx(this.sim.topo.nodes.get(link.a)), this.toPx(this.sim.topo.nodes.get(link.b))]; }

  /** Point at `frac` along a link. The two directions run in separate lanes. */
  pointOn(link, dir, frac, lane = 3.5) {
    let [p, q] = this.ends(link);
    if (dir) [p, q] = [q, p];
    const dx = q.x - p.x, dy = q.y - p.y, len = Math.hypot(dx, dy) || 1;
    return { x: p.x + dx * frac - (dy / len) * lane, y: p.y + dy * frac + (dx / len) * lane };
  }

  /** Area covered by a node's icon and name, relative to its position. */
  extent(n) {
    const k = this.k, role = n.id === this.sim.src || n.id === this.sim.dst || this.sim.floods.has(n.id) ? 14 : 0;
    return n.type === 'router' ? { hw: 48 * k, top: -62 * k, bottom: 36 * k + role } : { hw: 60 * k, top: -(n.type === 'host' ? 44 : 62) * k, bottom: 58 * k + role };
  }
  nodeAt(x, y, except) {
    for (const n of [...this.sim.topo.nodes.values()].reverse()) {
      const p = this.toPx(n), e = this.extent(n);
      if (n !== except && Math.abs(x - p.x) < e.hw * .85 && y > p.y + e.top && y < p.y + e.bottom * .8) return n;
    }
    return null;
  }
  linkAt(x, y) {
    // The label counts too: on a busy link it is easier to hit than the line.
    const label = this.labelAt(x, y);
    if (label) return label;
    let best = null, bestD = 11;
    for (const l of this.sim.topo.links.values()) {
      const [p, q] = this.ends(l);
      const dx = q.x - p.x, dy = q.y - p.y;
      const t = clamp(((x - p.x) * dx + (y - p.y) * dy) / (dx * dx + dy * dy || 1), 0, 1);
      const d = Math.hypot(x - p.x - t * dx, y - p.y - t * dy);
      if (d < bestD) { bestD = d; best = l; }
    }
    return best;
  }

  labelAt(x, y) {
    for (const [id, l] of this.labels || []) if (Math.abs(x - l.x) < l.hw && Math.abs(y - l.y) < l.hh) return this.sim.topo.links.get(id) || null;
    return null;
  }
  /** Moving packet under the pointer, nearest first. Link labels win. */
  packetAt(x, y) {
    if (this.labelAt(x, y)) return null;
    let best = null, bestD = 22;                          // generous, because the target moves
    for (const p of this.sim.packets) {
      if (!p.wire) continue;
      const at = this.packetPos(p), d = Math.hypot(x - at.x, y - at.y);
      if (d < bestD) { bestD = d; best = p; }
    }
    return best;
  }
  /** On-screen position: on the wire, or waiting at the sending end of a link. */
  packetPos(p) {
    if (!p.link || !this.sim.topo.links.has(p.link.id)) return this.lastPos || { x: 0, y: 0 };
    return this.pointOn(p.link, p.dir, p.wire ? clamp((this.sim.now - p.start) / p.travel, 0, 1) : 0);
  }

  /**
   * Called by the engine through onDrop. Lost packets leave a falling X.
   * Packets blocked by a firewall bounce back the way they came.
   */
  addDrop(p, place, reason) {
    if (!this.margin) return;
    const { nodes } = this.sim.topo, linked = place.link && nodes.has(place.link.a) && nodes.has(place.link.b);
    let pos = null, to = null;
    if (reason === 'blocked' && linked) {
      const len = Math.hypot(...((a, b) => [a.x - b.x, a.y - b.y])(...this.ends(place.link)));
      const edge = clamp(1 - 52 * this.k / len, .5, .95);
      pos = this.pointOn(place.link, place.dir, edge);
      to = this.pointOn(place.link, place.dir, edge - Math.min(.35, 80 * this.k / len));
      this.shields.set(place.node, this.time);
    } else if (place.node && nodes.has(place.node)) {
      const at = this.toPx(nodes.get(place.node));
      pos = { x: at.x, y: at.y + 24 * this.k };
    } else if (linked) pos = this.pointOn(place.link, place.dir, clamp(place.frac, .2, .85));
    if (!pos) return;
    if (this.effects.length > 90) this.effects.shift();
    this.effects.push({ x: pos.x + (to ? 0 : (Math.random() - .5) * 14), y: pos.y, to, at: this.time, side: Math.random() - .5 });
  }

  /* ---------- Frame ---------- */
  draw(dt) {
    this.time += dt;
    const resized = fitCanvas(this.canvas);
    const dpr = window.devicePixelRatio || 1;
    if (resized || !this.backdrop) {
      this.measure();
      this.sprites.clear();
      this.backdrop = this.w > 120 && this.h > 160 ? this.paintBackdrop(dpr) : null;
    }
    if (!this.backdrop) return;
    const c = this.ctx;
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.drawImage(this.backdrop, 0, 0);
    c.setTransform(dpr, 0, 0, dpr, 0, 0);

    const links = [...this.sim.topo.links.values()];
    this.drawActivePath(c);
    links.forEach((l) => this.drawLink(c, l));
    links.forEach((l) => this.drawLinkSecurity(c, l));
    this.drawDraft(c);
    links.forEach((l) => this.drawQueues(c, l));
    this.drawPackets(c);
    for (const n of this.sim.topo.nodes.values()) this.drawNode(c, n, dpr);
    this.placeLabels(c, links);
    links.forEach((l) => this.drawLinkLabel(c, l));
    this.drawShields(c);
    this.drawEffects(c);
  }

  /** Static scene: space, light trails, Earth, landing platform, satellite. */
  paintBackdrop(dpr) {
    const cv = document.createElement('canvas');
    cv.width = this.canvas.width;
    cv.height = this.canvas.height;
    const c = cv.getContext('2d'), { w, h } = this, rnd = randomSource(7);
    c.scale(dpr, dpr);
    const sky = c.createLinearGradient(0, 0, 0, h);
    sky.addColorStop(0, '#02050f'); sky.addColorStop(1, '#040a1c');
    c.fillStyle = sky; c.fillRect(0, 0, w, h);
    c.strokeStyle = 'rgba(60,120,210,.07)'; c.lineWidth = 1;
    c.beginPath();
    for (let x = .5; x < w; x += 34) { c.moveTo(x, 0); c.lineTo(x, h); }
    for (let y = .5; y < h; y += 34) { c.moveTo(0, y); c.lineTo(w, y); }
    c.stroke();
    stars(c, w, h, 260, rnd);

    const r = Math.min(h * .47, w * .29), cx = w / 2, cy = h * .5;
    // Light trails converge on the platform from both lower corners.
    c.globalCompositeOperation = 'lighter';
    for (let i = 0; i < 16; i++) {
      const left = i % 2 === 0, y = h * (.38 + rnd() * .6), x = left ? 0 : w, col = left ? '255,140,30' : '140,70,255';
      const ex = cx + (left ? -1 : 1) * r * (.9 + rnd() * .3), ey = cy + r * (.45 + rnd() * .3);
      const g = c.createLinearGradient(x, y, ex, ey);
      g.addColorStop(0, `rgba(${col},${.12 + rnd() * .4})`); g.addColorStop(1, `rgba(${col},0)`);
      c.strokeStyle = g; c.lineWidth = .8 + rnd() * 1.8;
      c.beginPath(); c.moveTo(x, y); c.quadraticCurveTo(x + (left ? 1 : -1) * w * .13, ey, ex, ey); c.stroke();
    }
    const halo = c.createRadialGradient(cx, cy, r * .9, cx, cy, r * 1.35);
    halo.addColorStop(0, 'rgba(40,140,255,.6)'); halo.addColorStop(.25, 'rgba(30,100,255,.22)'); halo.addColorStop(1, 'rgba(20,70,255,0)');
    c.fillStyle = halo; c.beginPath(); c.arc(cx, cy, r * 1.35, 0, 7); c.fill();
    c.globalCompositeOperation = 'source-over';

    // Orbit rings: back halves behind the globe, front halves across it.
    const floor = cy + r * .32;
    const ring = (kx, ky, width, back) => {
      const g = c.createLinearGradient(cx - r * kx, 0, cx + r * kx, 0);
      ['#ff8a14', '#ffb43c', '#4a8cff', '#b04bff'].forEach((col, i) => g.addColorStop(i / 3, col));
      c.beginPath(); c.ellipse(cx, floor, r * kx, r * ky, 0, back ? Math.PI : 0, back ? 2 * Math.PI : Math.PI);
      c.neonShadow = back ? 'transparent' : '#6a6cff';
      c.strokeStyle = g; c.lineWidth = width * 5; c.globalAlpha = .16; c.stroke(); c.globalAlpha = 1;
      neon(c, g, width, back ? 0 : 8, dpr);
    };
    const RINGS = [[1.16, .38, 2.2], [1.34, .47, 1], [1.62, .53, .7]];
    RINGS.forEach((a) => ring(...a, true));
    c.drawImage(paintEarth(Math.round(Math.min(1000, r * 2 * dpr)), 62, 20), cx - r, cy - r, r * 2, r * 2);
    c.beginPath(); c.arc(cx, cy, r, 0, 7);
    neon(c, '#3ea8ff', 1.8, 24, dpr);
    RINGS.forEach((a) => ring(...a, false));

    this.paintSatellite(c, w * .3, h * .16, clamp(this.k, .7, 1.2));
    return cv;
  }

  paintSatellite(c, x, y, k) {
    c.save();
    c.translate(x, y); c.rotate(-.42); c.scale(k, k);
    c.lineJoin = 'round';
    for (const s of [-1, 1]) {
      c.fillStyle = '#7e8ba6'; c.fillRect(s > 0 ? 9 : -17, -1.5, 8, 3);
      const g = c.createLinearGradient(0, -10, 0, 10);
      g.addColorStop(0, '#5a6cf0'); g.addColorStop(1, '#1b226e');
      c.fillStyle = g; c.strokeStyle = '#aeb8ff'; c.lineWidth = .8;
      const px = s > 0 ? 17 : -51;
      c.fillRect(px, -9, 34, 18); c.strokeRect(px, -9, 34, 18);
      c.beginPath();
      for (let i = 1; i < 5; i++) { c.moveTo(px + i * 6.8, -9); c.lineTo(px + i * 6.8, 9); }
      c.moveTo(px, 0); c.lineTo(px + 34, 0); c.stroke();
    }
    const body = c.createLinearGradient(-9, -10, 9, 10);
    body.addColorStop(0, '#f0e2c4'); body.addColorStop(.5, '#a18a62'); body.addColorStop(1, '#40351f');
    c.fillStyle = body; c.beginPath(); c.roundRect(-9, -11, 18, 22, 2); c.fill();
    c.strokeStyle = '#d8e2f5'; c.fillStyle = '#8f9bb5';
    c.beginPath(); c.ellipse(0, 15, 8, 3.6, 0, 0, 7); c.fill(); c.stroke();
    c.restore();
  }

  drawActivePath(c) {
    const path = this.sim.path;
    if (!path) return;
    c.save();
    c.beginPath();
    path.forEach((id, i) => { const p = this.toPx(this.sim.topo.nodes.get(id)); i ? c.lineTo(p.x, p.y) : c.moveTo(p.x, p.y); });
    c.lineJoin = 'round'; c.lineCap = 'butt';
    c.strokeStyle = 'rgba(150,70,255,.33)'; c.lineWidth = 22 * this.k; c.stroke();
    c.strokeStyle = 'rgba(215,170,255,.85)'; c.lineWidth = 16 * this.k;
    c.setLineDash([2, 18]);
    c.lineDashOffset = -this.time * .03;                   // dashes run towards the destination
    c.stroke();
    c.restore();
  }

  drawLink(c, l) {
    const [p, q] = this.ends(l), k = this.k;
    const selected = this.view.selected === l, hover = this.view.hover === l;
    const u = linkUtil(l), color = heatColor(u);
    c.save();
    c.beginPath(); c.moveTo(p.x, p.y); c.lineTo(q.x, q.y);
    if (selected || hover) { c.strokeStyle = `rgba(255,255,255,${selected ? .5 : .25})`; c.lineWidth = 13 * k; c.stroke(); }
    if (l.up) {
      c.strokeStyle = color;
      for (const [width, alpha] of [[16, .1 + .1 * u], [10, .22 + .1 * u], [5, 1]]) { c.lineWidth = width * k; c.globalAlpha = alpha; c.stroke(); }
      c.strokeStyle = u > UTIL_RED ? '#ffd27a' : '#eaffea'; c.lineWidth = 1.5 * k; c.globalAlpha = .75; c.stroke();
    } else {
      c.strokeStyle = '#02050f'; c.lineWidth = 7 * k; c.stroke();
      c.strokeStyle = '#8496b5'; c.lineWidth = 2.5 * k; c.setLineDash([7, 9]); c.stroke();
    }
    c.restore();
    if (l.up && !l.hot) return;

    // Warning sign on congested links, a cross on links that are down.
    const at = l.up && (l.tapped || !l.tls) ? .25 : .5;        // leave room for the padlock
    const x = p.x + (q.x - p.x) * at, y = p.y + (q.y - p.y) * at, s = 15 * k;
    c.save();
    c.translate(x, y); c.lineJoin = c.lineCap = 'round';
    if (l.up) {
      c.beginPath(); c.moveTo(0, -s * 1.25); c.lineTo(s * 1.2, s * .8); c.lineTo(-s * 1.2, s * .8); c.closePath();
      c.strokeStyle = 'rgba(255,60,30,.4)'; c.lineWidth = 8 * k; c.stroke();
      c.fillStyle = '#2a0508'; c.fill(); c.strokeStyle = '#ff5a2a'; c.lineWidth = 2.6 * k; c.stroke();
      c.strokeStyle = '#ffe0c0'; c.lineWidth = 2.8 * k;
      c.beginPath(); c.moveTo(0, -s * .45); c.lineTo(0, s * .15); c.moveTo(0, s * .48); c.lineTo(0, s * .49); c.stroke();
    } else {
      c.fillStyle = '#160a12'; c.strokeStyle = '#8496b5'; c.lineWidth = 2 * k;
      c.beginPath(); c.arc(0, 0, s * .8, 0, 7); c.fill(); c.stroke();
      c.strokeStyle = COLOR.red; c.lineWidth = 3 * k;
      c.beginPath(); c.moveTo(-s * .3, -s * .3); c.lineTo(s * .3, s * .3); c.moveTo(s * .3, -s * .3); c.lineTo(-s * .3, s * .3); c.stroke();
    }
    c.restore();
  }

  /** Buffer fill next to the transmitting end: one cell per queue slot. */
  drawQueues(c, l) {
    if (!l.up) return;
    const [p, q] = this.ends(l), k = this.k;
    const len = Math.hypot(q.x - p.x, q.y - p.y);
    l.dirs.forEach((dir, d) => {
      if (!dir.queue.length || len < 170 * k) return;
      const cells = Math.min(12, l.buf), full = Math.ceil((dir.queue.length / l.buf) * cells);
      const from = d ? q : p, to = d ? p : q, angle = Math.atan2(to.y - from.y, to.x - from.x);
      const up = Math.cos(angle) < 0 ? 1 : -1;             // keep the gauge above the line
      c.save();
      c.translate(from.x, from.y); c.rotate(angle); c.scale(k, k);
      for (let i = 0; i < cells; i++) {
        c.fillStyle = i < full ? heatColor(dir.queue.length / l.buf) : 'rgba(130,165,215,.3)';
        c.fillRect(54 + i * 5, up > 0 ? 10 : -21, 3.5, 11);
      }
      c.restore();
    });
  }

  drawPackets(c) {
    const { now, packets } = this.sim, k = Math.max(.85, this.k);
    for (const p of packets) {
      if (!p.wire) continue;                               // queued packets show in the gauge
      const { x, y } = this.pointOn(p.link, p.dir, clamp((now - p.start) / p.travel, 0, 1));
      const hostile = p.cls === 'attack', color = packetColor(p), size = hostile ? .85 : 1;
      c.fillStyle = color;
      c.globalAlpha = .22; c.beginPath(); c.arc(x, y, 11 * k * size, 0, 7); c.fill();
      c.globalAlpha = .55; c.beginPath(); c.arc(x, y, 7 * k * size, 0, 7); c.fill();
      c.globalAlpha = 1; c.fillStyle = hostile ? '#ffd0d5' : '#fff'; c.beginPath(); c.arc(x, y, 3.8 * k * size, 0, 7); c.fill();
    }
    const p = this.view.packet;
    if (p && !p.dead && !p.done) {
      const { x, y } = this.lastPos = this.packetPos(p), spin = performance.now() / 500;
      c.strokeStyle = '#fff'; c.lineWidth = 2;
      for (let i = 0; i < 4; i++) { c.beginPath(); c.arc(x, y, 17 * k, spin + i * 1.57, spin + i * 1.57 + .9); c.stroke(); }
    }
  }

  drawEffects(c) {
    this.effects = this.effects.filter((e) => this.time - e.at < 900);
    for (const e of this.effects) {
      const t = (this.time - e.at) / 900;
      if (e.to) {                                          // bounced off a firewall
        const out = 1 - (1 - t) ** 3, x = e.x + (e.to.x - e.x) * out, y = e.y + (e.to.y - e.y) * out - Math.sin(out * Math.PI) * 16 * this.k;
        c.globalAlpha = 1 - t; c.fillStyle = '#ff6b7b';
        c.beginPath(); c.arc(x, y, 4.5 * this.k, 0, 7); c.fill();
        c.strokeStyle = '#ffd0d5'; c.lineWidth = 1.2; c.stroke();
        continue;
      }
      const x = e.x + e.side * 34 * t, y = e.y + 38 * t * t, s = 5.5 + 2 * (1 - t);
      c.lineCap = 'round';
      c.beginPath(); c.moveTo(x - s, y - s); c.lineTo(x + s, y + s); c.moveTo(x + s, y - s); c.lineTo(x - s, y + s);
      c.strokeStyle = COLOR.red;
      c.globalAlpha = (1 - t) * .35; c.lineWidth = 7; c.stroke();
      c.globalAlpha = 1 - t; c.lineWidth = 2.6; c.stroke();
    }
    c.globalAlpha = 1;
  }

  /**
   * Shield beside a router that has defences. It flares up on each block.
   * Drawn last, so that labels cannot hide it.
   */
  drawShields(c) {
    for (const n of this.sim.topo.nodes.values()) {
      if (n.type !== 'router' || !(n.acl.length || n.scrub)) continue;
      const { x, y } = this.toPx(n), age = (this.time - (this.shields.get(n.id) ?? -1e9)) / 500, hot = Math.max(0, 1 - age);
      c.save();
      c.translate(x + 45 * this.k, y - 20 * this.k); c.scale(this.k * (1 + hot * .35), this.k * (1 + hot * .35));
      c.beginPath(); c.moveTo(0, -14); c.lineTo(12, -9); c.lineTo(12, 1); c.quadraticCurveTo(11, 11, 0, 16); c.quadraticCurveTo(-11, 11, -12, 1); c.lineTo(-12, -9); c.closePath();
      c.lineJoin = c.lineCap = 'round';
      c.strokeStyle = `rgba(80,230,255,${.25 + hot * .5})`; c.lineWidth = 7; c.stroke();
      c.fillStyle = hot ? '#0d6c9c' : '#07304f'; c.fill(); c.strokeStyle = '#7ff0ff'; c.lineWidth = 2; c.stroke();
      c.strokeStyle = '#fff'; c.lineWidth = 2.6; c.beginPath(); c.moveTo(-5, 1); c.lineTo(-1, 5); c.lineTo(6, -4); c.stroke();
      c.restore();
    }
  }

  /** Padlock on plaintext or tapped links, plus an eye while someone listens. */
  drawLinkSecurity(c, l) {
    if (l.tls && !l.tapped) return;
    const [p, q] = this.ends(l), k = this.k, color = l.tls ? COLOR.green : '#ff8a3d';
    const badge = (t, paint) => {
      c.save();
      c.translate(p.x + (q.x - p.x) * t, p.y + (q.y - p.y) * t); c.scale(k, k);
      c.lineCap = c.lineJoin = 'round';
      c.beginPath(); c.arc(0, 0, 13, 0, 7); c.fillStyle = '#050b1c'; c.fill();
      paint();
      c.restore();
    };
    badge(l.tapped ? .4 : .5, () => {
      c.strokeStyle = color; c.lineWidth = 1.8; c.stroke();
      c.fillStyle = color; c.beginPath(); c.roundRect(-5.5, -1, 11, 8, 1.5); c.fill();
      c.lineWidth = 2; c.beginPath();
      if (l.tls) { c.moveTo(-3.5, -1); c.lineTo(-3.5, -4); c.arc(0, -4, 3.5, Math.PI, 0); c.lineTo(3.5, -1); }
      else { c.moveTo(-3.5, -1); c.lineTo(-3.5, -5); c.arc(0, -5, 3.5, Math.PI, -.3); }
      c.stroke();
    });
    if (l.tapped) badge(.6, () => {
      c.strokeStyle = COLOR.red; c.lineWidth = 1.8; c.stroke();
      c.strokeStyle = '#ffb3bb'; c.beginPath(); c.moveTo(-8, 0); c.quadraticCurveTo(0, -8, 8, 0); c.quadraticCurveTo(0, 8, -8, 0); c.stroke();
      c.fillStyle = COLOR.red; c.beginPath(); c.arc(0, 0, 3, 0, 7); c.fill();
    });
  }

  /**
   * Finds a spot for every link label. Each label tries several places along
   * both sides of its link and takes the one covering the fewest nodes, labels
   * and other links. Recomputed only when the layout or a label changes.
   */
  placeLabels(c, links) {
    const nodes = [...this.sim.topo.nodes.values()];
    const key = [this.w, this.h, ...this.reserved.map((b) => b.hh), ...nodes.map((n) => `${n.id},${n.x},${n.y},${n.id === this.sim.src || n.id === this.sim.dst}`), ...links.map((l) => `${l.id},${l.lat},${l.bw},${l.up}`)].join(';');
    if (key === this.labelKey) return;
    this.labelKey = key;
    this.labels = new Map();
    this.labelSize = Math.max(11.5, 14.5 * this.k);
    const taken = [...this.reserved, ...nodes.map((n) => {
      const p = this.toPx(n), e = this.extent(n);
      return { x: p.x, y: p.y + (e.top + e.bottom) / 2, hw: e.hw, hh: (e.bottom - e.top) / 2 };
    })];
    const overlap = (a, b) => Math.max(0, a.hw + b.hw + 3 - Math.abs(a.x - b.x)) * Math.max(0, a.hh + b.hh + 3 - Math.abs(a.y - b.y));
    c.font = `600 ${this.labelSize}px ${FONT}`;
    const u = rem();
    for (const l of links) {
      const [p, q] = this.ends(l);
      const dx = q.x - p.x, dy = q.y - p.y, len = Math.hypot(dx, dy) || 1;
      const lines = l.up ? [`${l.lat}ms`, fmtBw(l.bw).replace(' ', '')] : ['Down'];
      const hw = Math.max(...lines.map((t) => c.measureText(t).width)) / 2 + 9 * this.k, hh = lines.length * this.labelSize * .62 + 4;
      const off = (Math.abs(dy) * hw + Math.abs(dx) * hh) / len + 13 * this.k;
      let best = null;
      for (const side of [1, -1]) for (const t of [.5, .4, .6, .3, .7]) {
        const nx = (-dy / len) * side, ny = (dx / len) * side;
        const box = {
          x: clamp(p.x + dx * t + nx * off, hw + 4, this.w - hw - 4),
          y: clamp(p.y + dy * t + ny * off, hh + 6, this.h - hh - 5.4 * u), hw, hh, lines,
        };
        let score = Math.abs(t - .5) * 60;
        // Prefer the side facing away from the canvas centre.
        if (nx * (box.x - this.w / 2) + ny * (box.y - this.h / 2) < 0) score += 25;
        for (const o of taken) score += overlap(box, o);
        for (const o of links) {
          if (o === l) continue;
          const [a, b] = this.ends(o);
          for (let i = 1; i < 12; i++) {
            const x = a.x + ((b.x - a.x) * i) / 12, y = a.y + ((b.y - a.y) * i) / 12;
            if (Math.abs(x - box.x) < hw && Math.abs(y - box.y) < hh) score += 80;
          }
        }
        if (!best || score < best.score) best = { ...box, score };
      }
      taken.push(best);
      this.labels.set(l.id, best);
    }
  }

  drawLinkLabel(c, l) {
    const { x, y, hw, hh, lines } = this.labels.get(l.id), u = linkUtil(l);
    const color = !l.up ? '#a9bbd8' : u > UTIL_RED ? '#ff8a96' : u >= UTIL_AMBER ? '#ffdc7a' : '#6dff8c';
    c.beginPath(); c.roundRect(x - hw, y - hh, hw * 2, hh * 2, 6 * this.k);
    c.fillStyle = u > UTIL_RED ? 'rgba(38,3,10,.92)' : 'rgba(3,16,14,.88)'; c.fill();
    c.strokeStyle = this.view.selected === l ? '#fff' : l.up ? heatColor(u) : '#8496b5';
    c.globalAlpha = u > UTIL_RED || this.view.selected === l ? 1 : .4; c.lineWidth = 1.3; c.stroke(); c.globalAlpha = 1;
    c.font = `600 ${this.labelSize}px ${FONT}`; c.fillStyle = color;
    c.textAlign = 'center'; c.textBaseline = 'middle';
    lines.forEach((t, i) => c.fillText(t, x, y + (i - (lines.length - 1) / 2) * this.labelSize * 1.2 + .5));
  }

  /* ---------- Nodes ---------- */

  drawNode(c, n, dpr) {
    const { x, y } = this.toPx(n), k = this.k, v = this.view, sim = this.sim;
    const accent = n.type === 'server' ? '#a855ff' : '#2aa8ff';
    c.save();
    c.translate(x, y);

    // Expanding ring: this node just exchanged distance vectors.
    if (sim.dv && sim.dv.k < sim.dv.rounds.length - 1 && n.type === 'router') {
      const t = clamp((sim.now - sim.dv.at) / DV_ROUND_MS, 0, 1);
      c.globalAlpha = 1 - t; c.strokeStyle = '#d58bff'; c.lineWidth = 3;
      c.beginPath(); c.ellipse(0, 6 * k, (46 + 40 * t) * k, (20 + 18 * t) * k, 0, 0, 7); c.stroke();
      c.globalAlpha = 1;
    }
    const mark = v.target === n ? COLOR.green : v.selected === n ? '#fff' : v.hover === n ? 'rgba(255,255,255,.5)' : null;
    if (mark) {
      const e = n.type === 'router' ? [54, 25, 10] : [68, 26, 26];
      c.strokeStyle = mark; c.lineWidth = 2;
      c.beginPath(); c.ellipse(0, e[2] * k, e[0] * k, e[1] * k, 0, 0, 7); c.stroke();
    }
    const s = this.sprite(n.type, dpr), size = s.width / dpr;
    c.drawImage(s, -size / 2, -size / 2, size, size);

    const labelY = (n.type === 'router' ? -47 : 45) * k, fs = Math.max(13, 18 * k);
    c.font = `600 ${fs}px ${FONT}`; c.textAlign = 'center'; c.textBaseline = 'middle';
    const hw = Math.max(c.measureText(n.id).width / 2 + 11 * k, 28 * k), hh = fs * .78;
    c.beginPath(); c.roundRect(-hw, labelY - hh, hw * 2, hh * 2, 6 * k);
    c.fillStyle = 'rgba(2,7,20,.94)'; c.fill();
    c.strokeStyle = accent; c.globalAlpha = .3; c.lineWidth = 5; c.stroke(); c.globalAlpha = 1; c.lineWidth = 1.6; c.stroke();
    c.fillStyle = '#fff'; c.fillText(n.id, 0, labelY + 1);
    const flooding = sim.floods.has(n.id);
    if (flooding || n.id === sim.src || n.id === sim.dst) {
      c.font = `600 ${Math.max(11, 12.5 * k)}px ${FONT}`;
      c.fillStyle = flooding ? '#ff7f8e' : n.id === sim.src ? '#ffc45a' : '#d9a6ff';
      c.fillText(flooding ? 'Flooding' : n.id === sim.src ? 'Source' : 'Destination', 0, n.type === 'router' ? 40 * k + 4 : labelY + hh + 9);
    }
    c.restore();
  }

  /** Node artwork with real blur, rendered once per type and size. */
  sprite(type, dpr) {
    let s = this.sprites.get(type);
    if (s) return s;
    s = document.createElement('canvas');
    s.width = s.height = Math.ceil(170 * this.k * dpr);
    const c = s.getContext('2d');
    c.translate(s.width / 2, s.height / 2);
    c.scale(this.k * dpr, this.k * dpr);
    c.lineJoin = c.lineCap = 'round';
    this[`${type}Art`](c, this.k * dpr);
    this.sprites.set(type, s);
    return s;
  }

  /** Elliptical slab: side wall plus top face. */
  slab(c, y, rx, ry, height, side, top, edge, glow) {
    const g = c.createLinearGradient(-rx, 0, rx, 0);
    g.addColorStop(0, side[0]); g.addColorStop(.3, side[1]); g.addColorStop(.55, side[2]); g.addColorStop(1, side[0]);
    c.beginPath(); c.moveTo(-rx, y); c.lineTo(-rx, y + height); c.ellipse(0, y + height, rx, ry, 0, Math.PI, 0, true); c.lineTo(rx, y); c.closePath();
    c.fillStyle = g; c.shadowColor = edge; c.shadowBlur = glow; c.fill(); c.shadowBlur = 0;
    c.beginPath(); c.ellipse(0, y, rx, ry, 0, 0, 7); c.fillStyle = top; c.fill();
    c.strokeStyle = edge; c.lineWidth = 1.8; c.shadowBlur = glow; c.stroke(); c.shadowBlur = 0;
  }

  routerArt(c, z) {
    const metal = ['#0a1426', '#4d6890', '#22375a'];
    this.slab(c, 15, 45, 16, 6, metal, '#0a1c3c', '#1f8dff', 14 * z);
    const top = c.createLinearGradient(0, -22, 0, 8);
    top.addColorStop(0, '#5cc8ff'); top.addColorStop(.5, '#1f86e0'); top.addColorStop(1, '#0c4a9a');
    this.slab(c, -8, 42, 15, 18, ['#0b1930', '#6b8db8', '#27456f'], top, '#6fd2ff', 10 * z);
    c.strokeStyle = 'rgba(170,215,255,.55)'; c.lineWidth = 1.2;
    c.beginPath(); c.ellipse(0, 2, 42, 15, 0, .1, Math.PI - .1); c.stroke();
    for (let i = 0; i < 5; i++) { c.fillStyle = i % 2 ? '#8ff0ff' : '#2fb4ff'; c.fillRect(-14 + i * 6, 17.5 - Math.abs(i - 2) * .4, 3.4, 2.6); }
    // Four crossing arrows, flattened to sit on the top face.
    c.save(); c.translate(0, -8); c.scale(1, .42);
    c.strokeStyle = '#fff'; c.lineWidth = 4; c.shadowColor = '#bfe9ff'; c.shadowBlur = 5 * z;
    for (const [a, out] of [[.7, 1], [2.44, 0], [3.84, 1], [5.58, 0]]) {
      c.save(); c.rotate(a);
      c.beginPath(); c.moveTo(6, 0); c.lineTo(26, 0);
      if (out) { c.moveTo(18, -8); c.lineTo(27, 0); c.lineTo(18, 8); } else { c.moveTo(14, -8); c.lineTo(5, 0); c.lineTo(14, 8); }
      c.stroke(); c.restore();
    }
    c.restore();
  }

  pedestal(c, z, edge, deep) {
    this.slab(c, 32, 62, 20, 9, ['#070d1c', '#3b4c70', '#17233c'], '#071126', edge, 14 * z);
    this.slab(c, 23, 49, 15, 7, ['#070d1c', '#3b4c70', deep], deep, edge, 16 * z);
    c.strokeStyle = '#fff'; c.globalAlpha = .45; c.lineWidth = .8;
    c.beginPath(); c.ellipse(0, 23, 49, 15, 0, 0, 7); c.stroke(); c.globalAlpha = 1;
  }

  hostArt(c, z) {
    this.pedestal(c, z, '#1f9dff', '#0c3a78');
    const quad = (pts, fill, stroke) => { c.beginPath(); pts.forEach(([x, y], i) => (i ? c.lineTo(x, y) : c.moveTo(x, y))); c.closePath(); c.fillStyle = fill; c.fill(); if (stroke) { c.strokeStyle = stroke; c.lineWidth = 1.4; c.stroke(); } };
    c.shadowColor = '#2aa8ff'; c.shadowBlur = 12 * z;
    quad([[-26, -36], [20, -41], [25, -4], [-20, 5]], '#0a1830', '#9fdcff');
    c.shadowBlur = 0;
    const g = c.createLinearGradient(-20, -34, 20, 0);
    g.addColorStop(0, '#7fd8ff'); g.addColorStop(.45, '#1f7fe0'); g.addColorStop(1, '#0a2f78');
    quad([[-22, -32], [17, -36.5], [21, -7], [-17, 1]], g);
    quad([[-22, -32], [0, -34.5], [-8, -1], [-17, 1]], 'rgba(255,255,255,.14)');
    quad([[-20, 5], [25, -4], [42, 11], [-5, 23]], '#1d3a68', '#9fdcff');
    quad([[-5, 23], [42, 11], [42, 14], [-5, 26.5]], '#0c1c38', '#5fb8f0');
    c.strokeStyle = 'rgba(190,232,255,.75)'; c.lineWidth = 1.1;
    for (let i = 0; i < 3; i++) { const o = i * 3.6; c.beginPath(); c.moveTo(-13 + o * .9, 7 + o); c.lineTo(23 + o * 1.05, -.6 + o); c.stroke(); }
    quad([[9, 14.5], [19, 12], [24, 14.8], [13, 17.6]], '#2f5c98');
  }

  serverArt(c, z) {
    this.pedestal(c, z, '#a24bff', '#3a1080');
    const quad = (pts, fill) => { c.beginPath(); pts.forEach(([x, y], i) => (i ? c.lineTo(x, y) : c.moveTo(x, y))); c.closePath(); c.fillStyle = fill; c.fill(); c.strokeStyle = '#d5a8ff'; c.lineWidth = 1.2; c.stroke(); };
    c.shadowColor = '#a24bff'; c.shadowBlur = 16 * z;
    quad([[-22, -47], [7, -40], [7, 30], [-22, 21]], '#1d1340');
    c.shadowBlur = 0;
    const g = c.createLinearGradient(7, 0, 25, 0);
    g.addColorStop(0, '#5b2cb8'); g.addColorStop(1, '#2a1266');
    quad([[7, -40], [25, -49], [25, 18], [7, 30]], g);
    quad([[-22, -47], [-3, -56], [25, -49], [7, -40]], '#7a45d8');
    for (let i = 0; i < 6; i++) {
      const y = -40 + i * 10.4;
      c.beginPath(); c.moveTo(-19, y); c.lineTo(4, y + 5.6 * (1 + i * .05)); c.lineTo(4, y + 11.6 + i * .28); c.lineTo(-19, y + 6.4); c.closePath();
      c.fillStyle = '#3a2578'; c.fill();
      c.fillStyle = i % 3 ? '#5dff9a' : '#ffb03a'; c.fillRect(-16.5, y + 2.4, 2.6, 2.6);
      c.strokeStyle = '#c79bff'; c.lineWidth = 1.5; c.beginPath(); c.moveTo(-10, y + 5.2); c.lineTo(1, y + 8); c.stroke();
    }
  }

  drawDraft(c) {
    const d = this.view.draft;
    if (!d) return;
    const p = this.toPx(d.from);
    c.save();
    c.strokeStyle = this.view.target ? COLOR.green : COLOR.cyan;
    c.lineWidth = 3; c.setLineDash([8, 7]);
    c.beginPath(); c.moveTo(p.x, p.y); c.lineTo(d.x, d.y); c.stroke();
    c.restore();
  }

  /** Corner world map with the live topology laid over it. */
  drawMap(canvas) {
    if (!canvas.clientWidth) return;
    const dpr = window.devicePixelRatio || 1, w = canvas.clientWidth, h = canvas.clientHeight;
    if (fitCanvas(canvas) || !this.mapArt) {
      this.mapArt = document.createElement('canvas');
      this.mapArt.width = canvas.width; this.mapArt.height = canvas.height;
      const m = this.mapArt.getContext('2d'), step = 1.6;
      m.scale(dpr, dpr);
      for (let y = 4; y < h - 4; y += step) for (let x = 5; x < w - 5; x += step) {
        const v = landAt(-170 + ((x - 5) / (w - 10)) * 358, 80 - ((y - 4) / (h - 8)) * 138);
        if (v < .42) continue;
        m.fillStyle = v < .75 ? '#46b4ff' : (x + y) % 5 < 1.6 ? '#2a78c8' : '#123f7c';
        m.fillRect(x, y, step * .82, step * .82);
      }
    }
    const c = canvas.getContext('2d'), topo = this.sim.topo;
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.clearRect(0, 0, canvas.width, canvas.height);
    c.drawImage(this.mapArt, 0, 0);
    c.setTransform(dpr, 0, 0, dpr, 0, 0);
    const at = (n) => [w * (.1 + .8 * n.x), h * (.2 + .6 * n.y)];
    for (const l of topo.links.values()) {
      if (!l.up) continue;
      c.strokeStyle = heatColor(linkUtil(l)); c.lineWidth = 1; c.globalAlpha = .8;
      c.beginPath(); c.moveTo(...at(topo.nodes.get(l.a))); c.lineTo(...at(topo.nodes.get(l.b))); c.stroke();
    }
    c.globalAlpha = 1;
    for (const n of topo.nodes.values()) { c.fillStyle = n.type === 'server' ? '#e2b5ff' : '#fff'; c.beginPath(); c.arc(...at(n), 2, 0, 7); c.fill(); }
  }
}

/* ==========================================================================
   7. CHARTS
   ========================================================================== */

function niceMax(v) {
  const mag = 10 ** Math.floor(Math.log10(Math.max(v, 1)));
  return [1, 2, 4, 5, 10].map((m) => m * mag).find((m) => m >= v);
}

function prepare(canvas) {
  fitCanvas(canvas);
  const dpr = window.devicePixelRatio || 1, c = canvas.getContext('2d');
  c.setTransform(dpr, 0, 0, dpr, 0, 0);
  c.clearRect(0, 0, canvas.clientWidth, canvas.clientHeight);
  return { c, w: canvas.clientWidth, h: canvas.clientHeight, u: rem() };
}

/** Glowing polyline with round markers. Points are [x, y], null breaks the line. */
function glowLine(c, pts, color, { dash, every, width = 2 } = {}) {
  c.save();
  c.lineJoin = 'round'; c.strokeStyle = color;
  c.beginPath();
  let pen = false;
  for (const p of pts) { if (!p) { pen = false; continue; } pen ? c.lineTo(...p) : c.moveTo(...p); pen = true; }
  if (dash) c.setLineDash(dash);
  else { c.globalAlpha = .25; c.lineWidth = width * 3; c.stroke(); c.globalAlpha = 1; }
  c.lineWidth = width; c.stroke();
  if (every) pts.forEach((p, i) => { if (p && (i + every.shift) % every.n === 0) { c.fillStyle = color; c.beginPath(); c.arc(...p, 3, 0, 7); c.fill(); } });
  c.restore();
}

/** series: [{ of: sample => value or null, color, dash, fill, marks }] */
function lineChart(canvas, history, series, { max, floor = 1, unit = '', empty } = {}) {
  const { c, w, h, u } = prepare(canvas);
  if (w < 60 || h < 40) return;
  const L = 2.9 * u, B = 1.35 * u, T = .55 * u, R = .8 * u, plotW = w - L - R, plotH = h - T - B;
  const span = HISTORY * SAMPLE_MS;
  const t1 = Math.max(span, history.length ? history[history.length - 1].t : 0), t0 = t1 - span;
  const data = series.map((s) => history.map(s.of));
  max = max || niceMax(Math.max(floor, ...data.flat().map((v) => v || 0)));
  const X = (t) => L + ((t - t0) / span) * plotW, Y = (v) => T + plotH * (1 - clamp(v / max, 0, 1));

  c.font = `500 ${Math.max(11, .8 * u)}px ${FONT}`; c.fillStyle = '#dce8fb'; c.lineWidth = 1;
  c.textAlign = 'right'; c.textBaseline = 'middle';
  for (const f of [0, .5, 1]) {
    c.strokeStyle = f ? 'rgba(80,140,230,.28)' : '#9fb9e0';
    const y = Math.round(Y(max * f)) + .5;
    c.beginPath(); c.moveTo(L, y); c.lineTo(w - R, y); c.stroke();
    c.fillText(`${+(max * f).toFixed(1)}${unit}`, L - 7, y);
  }
  c.strokeStyle = '#9fb9e0'; c.beginPath(); c.moveTo(L + .5, T - 3); c.lineTo(L + .5, h - B); c.stroke();
  c.textAlign = 'center';
  for (let t = Math.ceil(t0 / 400) * 400; t <= t1; t += 400) {
    const x = X(t);
    c.strokeStyle = 'rgba(80,140,230,.28)'; c.beginPath(); c.moveTo(x, T); c.lineTo(x, h - B); c.stroke();
    if (x < w - R - 4 || t === t1) c.fillText(`${(t / 1000).toFixed(1)}s`, Math.min(x, w - 1.1 * u), h - B * .42);
  }
  if (!data.flat().some((v) => v != null)) {
    if (empty) c.fillText(empty, L + plotW / 2, T + plotH * .28);
    return;
  }
  c.save();
  c.beginPath(); c.rect(L, 0, plotW + R, h - B + 3); c.clip();
  series.forEach((s, i) => {
    const pts = history.map((p, j) => (data[i][j] == null ? null : [X(p.t), Y(data[i][j])]));
    const solid = pts.filter(Boolean);
    if (s.fill && solid.length) {
      const g = c.createLinearGradient(0, T, 0, h - B);
      g.addColorStop(0, s.fill); g.addColorStop(1, 'rgba(60,0,140,.12)');
      c.beginPath(); c.moveTo(solid[0][0], h - B); solid.forEach((p) => c.lineTo(...p)); c.lineTo(solid[solid.length - 1][0], h - B); c.closePath();
      c.fillStyle = g; c.fill();
    }
    // Markers are tied to sample time, so they travel with the line.
    const first = history.length ? Math.round(history[0].t / SAMPLE_MS) : 0;
    glowLine(c, pts, s.color, { dash: s.dash, width: s.dash ? 1.4 : 2, every: s.marks && { n: s.marks, shift: first } });
  });
  c.restore();
}

function ringChart(canvas, parts, big, small, thickness) {
  const { c, w, h, u } = prepare(canvas), size = Math.min(w, h), r = size / 2 - thickness * u / 2 - 5;
  const total = parts.reduce((s, p) => s + p[0], 0), cx = w / 2, cy = h / 2;
  if (r < 8) return;
  c.lineWidth = thickness * u;
  c.strokeStyle = '#10244a'; c.beginPath(); c.arc(cx, cy, r, 0, 7); c.stroke();
  let a = -Math.PI / 2;
  for (const [value, color] of parts) {
    if (!value) continue;
    const b = a + (value / total) * Math.PI * 2;
    c.strokeStyle = color;
    c.beginPath(); c.arc(cx, cy, r, a, b);
    c.globalAlpha = .22; c.lineWidth = thickness * u + 7; c.stroke(); c.globalAlpha = 1; c.lineWidth = thickness * u; c.stroke();
    a = b;
  }
  c.fillStyle = '#fff'; c.textAlign = 'center'; c.textBaseline = 'middle';
  c.font = `700 ${size * .2}px ${FONT}`; c.fillText(big, cx, cy - (small ? size * .055 : 0));
  if (small) { c.font = `600 ${Math.max(10.5, size * .115)}px ${FONT}`; c.fillStyle = small[1]; c.fillText(small[0], cx, cy + size * .12); }
}

function sparkline(canvas, values) {
  const { c, w, h } = prepare(canvas);
  if (w < 30) return;
  c.strokeStyle = 'rgba(40,200,90,.22)'; c.lineWidth = 1; c.setLineDash([2, 4]);
  for (let i = 0; i <= 4; i++) { const y = 6 + (h - 12) * i / 4; c.beginPath(); c.moveTo(0, y); c.lineTo(w, y); c.stroke(); }
  c.setLineDash([]);
  if (values.length < 2) return;
  const max = Math.max(1, ...values), pts = values.map((v, i) => [3 + (w - 8) * i / (HISTORY - 1), h - 6 - (h - 16) * v / max]);
  const g = c.createLinearGradient(0, 0, 0, h);
  g.addColorStop(0, 'rgba(29,251,82,.4)'); g.addColorStop(1, 'rgba(29,251,82,0)');
  c.beginPath(); c.moveTo(pts[0][0], h); pts.forEach((p) => c.lineTo(...p)); c.lineTo(pts[pts.length - 1][0], h); c.closePath(); c.fillStyle = g; c.fill();
  glowLine(c, pts, COLOR.green, { every: { n: 16, shift: 0 } });
}

/* ==========================================================================
   8. UI
   ========================================================================== */

const HINTS = {
  select: 'Drag to move. Drop on a node to link. Double-click to add. Click a packet to inspect it.',
  link: 'Drag from one node to another to link them.',
  router: 'Click empty space to place a router.',
  host: 'Click empty space to place a host.',
  server: 'Click empty space to place a server.',
  toggle: 'Click a link to cut or restore it.',
  delete: 'Click a node or link to delete it.',
};
const TOOL_KEYS = { v: 'select', l: 'link', r: 'router', h: 'host', s: 'server', t: 'toggle', x: 'delete' };

class UI {
  constructor() {
    this.$ = (id) => document.getElementById(id);
    this.entries = [];
    this.logDirty = true;
    this.sim = new Simulation({
      onLog: (kind, text) => this.log(kind, text),
      onDrop: (p, place, reason) => this.renderer?.addDrop(p, place, reason),
      onAlert: (kind, text) => this.toast(kind, text),
    });
    this.renderer = new Renderer(this.$('net'), this.sim);
    this.view = this.renderer.view;
    this.running = true;
    this.speed = 1.5;
    this.elapsed = 0;       // real running time (ms)
    this.tool = 'select';
    this.addType = 'router';
    this.defaults = { bw: 100, lat: 10, buf: 12 };
    this.drag = null;
    this.scenario = null;   // active read-only scenario
    this.card = null;       // packet being inspected { packet, resume }

    this.bindToolbar();
    this.bindSecurity();
    this.bindCanvas();
    this.bindKeys();
    this.setTool('select');
    this.bindChrome();
    const shared = /^#scenario=([a-z]+)$/.exec(location.hash);
    if (shared && Object.hasOwn(SCENARIOS, shared[1])) this.loadScenario(shared[1]);
    else this.loadPreset('mesh');
  }

  /* ---------- Event log ---------- */
  log(kind, text) {
    const time = new Date().toTimeString().slice(0, 8);
    this.entries.unshift({ kind, text, time });
    this.entries.length = Math.min(this.entries.length, LOG_LIMIT);
    this.logDirty = true;
  }

  /** Short notice in the corner. Kinds: ok, info, warn, bad. */
  toast(kind, text) {
    const box = this.$('toasts');
    if ([...box.children].some((t) => t.firstChild.textContent === text)) return;
    const el = document.createElement('div'), msg = document.createElement('span'), close = document.createElement('button');
    el.className = `toast ${kind}`;
    msg.textContent = text;
    close.textContent = '×';
    close.setAttribute('aria-label', 'Dismiss');
    close.addEventListener('click', () => el.remove());
    el.append(msg, close);
    box.append(el);
    while (box.children.length > 3) box.firstChild.remove();
    setTimeout(() => el.remove(), 6000);
  }

  /** Runs an action and turns any exception into a notice. */
  guard(what, action) {
    try { return action(); } catch (err) {
      this.toast('bad', `${what} failed: ${err instanceof RangeError ? err.message : 'unexpected error'}`);
      return undefined;
    }
  }

  /* ---------- Controls ---------- */
  bindToolbar() {
    const { $, sim } = this;
    const on = (id, ev, fn) => $(id).addEventListener(ev, fn);
    on('playBtn', 'click', () => this.setRunning(!this.running));
    on('resetBtn', 'click', () => { this.entries = []; this.renderer.effects = []; this.elapsed = 0; this.closeCard();
      if (this.scenario) return this.loadScenario(this.scenario.key);
      sim.reset(); this.log('info', 'Simulation reset'); this.refresh();
    });
    on('burstBtn', 'click', () => this.log(...(sim.sendBurst() ? ['ok', `Burst of ${BURST_SIZE} packets at ${BURST_MBPS} Mbps`] : ['warn', 'Pick a source and a destination first'])));
    on('streamToggle', 'change', (e) => { sim.streaming = e.target.checked; sim.restartFlow(); this.log('info', sim.streaming ? 'Stream started' : 'Stream stopped'); });
    on('tcpToggle', 'change', (e) => { this.setTcp(e.target.checked); sim.restartFlow(); this.log('info', sim.tcpEnabled ? 'TCP on: the window sets the rate' : `TCP off: constant ${sim.rate} Mbps`); });
    on('rate', 'input', (e) => this.setRate(+e.target.value));
    on('speed', 'input', (e) => { this.speed = +e.target.value; $('speedOut').textContent = `${this.speed.toFixed(1)}x`; this.fillTrack(e.target); });
    on('algoDijkstra', 'click', () => this.setAlgorithm('dijkstra'));
    on('algoBellman', 'click', () => this.setAlgorithm('bellman'));
    on('srcSelect', 'change', () => this.setFlow($('srcSelect').value, sim.dst));
    on('dstSelect', 'change', () => this.setFlow(sim.src, $('dstSelect').value));
    on('clearLog', 'click', () => { this.entries = []; this.logDirty = true; });
    on('exportBtn', 'click', () => this.exportJSON());
    on('importBtn', 'click', () => $('importFile').click());
    on('importFile', 'change', (e) => this.importJSON(e.target));
    $('tools').querySelectorAll('button').forEach((b) => b.addEventListener('click', () => this.setTool(b.dataset.tool)));
    $('presets').querySelectorAll('button').forEach((b) => b.addEventListener('click', () => this.loadPreset(b.dataset.preset)));

    // Link fields edit the selected link, or the defaults for new links.
    on('linkForm', 'submit', (e) => {
      e.preventDefault();
      if (!this.editable()) return;
      const link = this.selectedLink(), values = {};
      for (const [id, field, label] of [['linkBw', 'bw', 'Bandwidth'], ['linkLat', 'lat', 'Latency'], ['linkBuf', 'buf', 'Buffer']]) {
        values[field] = this.readNumber(id, label);
        if (values[field] === null) return;                // nothing is applied unless all are valid
      }
      for (const [field, v] of Object.entries(values)) if (link) sim.updateLink(link, field, v); else this.defaults[field] = v;
      if (!link) this.log('info', `New links: ${fmtBw(this.defaults.bw)}, ${this.defaults.lat} ms`);
      this.refresh();
    });
    on('viewAll', 'click', () => { this.fillTables(); $('tables').showModal(); });
    on('closeTables', 'click', () => $('tables').close());
    document.querySelectorAll('.fold').forEach((b) => b.addEventListener('click', () => {
      const open = b.getAttribute('aria-expanded') !== 'true';
      b.setAttribute('aria-expanded', open);
      b.closest('.panel').classList.toggle('shut', !open);
      this.paintFrames();
    }));
    this.fillTrack($('speed'));
  }

  /** Repaints the neon frames whenever the layout changes size. */
  bindChrome() {
    this.paintFrames();
    new ResizeObserver(() => this.paintFrames()).observe(this.$('app'));
    this.$('app').querySelector('.left').addEventListener('scroll', () => this.paintFrames());
  }
  paintFrames() {
    cancelAnimationFrame(this.chromeFrame);
    this.chromeFrame = requestAnimationFrame(() => paintChrome(this.$('chrome'), this.$('app')));
  }
  /** Colours a slider's track up to its thumb. */
  fillTrack(el) { el.style.setProperty('--p', `${((el.value - el.min) / (el.max - el.min)) * 100}%`); }

  /** Reads a number field. Invalid input gives a notice and returns null. */
  readNumber(id, label) {
    const el = this.$(id), v = Number(el.value);
    const ok = el.value.trim() !== '' && Number.isInteger(v) && v >= +el.min && v <= +el.max;
    el.classList.toggle('invalid', !ok);
    if (ok) return v;
    this.toast('warn', `${label} must be a whole number from ${el.min} to ${el.max}`);
    el.focus();
    return null;
  }

  setRunning(on) {
    this.running = on;
    this.$('playText').textContent = on ? 'Pause' : 'Play';
    this.$('playIcon').setAttribute('href', on ? '#i-pause' : '#i-play');
    this.$('statusText').textContent = on ? 'Simulation Running' : 'Simulation Paused';
    for (const id of ['status', 'topoDot', 'liveDot']) this.$(id).classList.toggle('paused', !on);
  }
  setRate(v) {
    this.sim.setRate(v);
    this.$('rate').value = v;
    this.showRate();
  }
  /** With TCP on the congestion window sets the rate, so the slider is idle. */
  showRate() {
    const tcp = this.sim.tcpEnabled;
    this.$('rate').disabled = tcp;
    this.$('rate').parentElement.classList.toggle('off', tcp);
    this.$('rateOut').textContent = tcp ? 'Set by TCP' : `${this.sim.rate} Mbps`;
    this.fillTrack(this.$('rate'));
  }
  setTcp(on) { this.sim.tcpEnabled = on; this.$('tcpToggle').checked = on; this.showRate(); }
  setAlgorithm(name) {
    this.$('algoDijkstra').setAttribute('aria-pressed', name === 'dijkstra');
    this.$('algoBellman').setAttribute('aria-pressed', name === 'bellman');
    this.sim.setAlgorithm(name);
    this.refresh();
  }
  setFlow(src, dst) {
    if (!this.editable()) return this.refresh();
    if (src === dst) {                                     // same node twice: swap the ends
      [src, dst] = [this.sim.dst, this.sim.src];
    }
    this.sim.setEndpoints(src || null, dst || null);
    this.refresh();
  }
  setTool(tool) {
    if (tool !== 'select' && !this.editable()) tool = 'select';
    this.tool = tool;
    if (NODE_PREFIX[tool]) this.addType = tool;
    this.$('tools').querySelectorAll('button').forEach((b) => b.setAttribute('aria-pressed', b.dataset.tool === tool));
    this.$('hint').textContent = HINTS[tool];
    this.$('net').style.cursor = tool === 'select' ? 'default' : 'crosshair';
  }

  /* ---------- Presets, export, import ---------- */
  loadPreset(key) {
    const p = PRESETS[key];
    this.leaveScenario();
    this.setTcp(p.tcp);
    if (p.rate) this.setRate(p.rate);
    this.markPreset(key);
    this.loadTopology(buildPreset(p), p.src, p.dst, p.name);
  }
  markPreset(key) { this.$('presets').querySelectorAll('button').forEach((b) => b.setAttribute('aria-pressed', b.dataset.preset === key)); }

  /* ---------- Read-only scenarios ---------- */

  loadScenario(key) {
    const p = SCENARIOS[key];
    this.scenario = { key, done: p.steps.map(() => false) };
    this.setTool('select');
    this.setTcp(p.tcp);
    this.setRate(p.rate);
    this.markPreset(null);
    this.$('streamToggle').checked = this.sim.streaming = true;
    this.sim.ttl = DEFAULT_TTL;
    this.$('ttl').value = DEFAULT_TTL;
    this.loadTopology(buildPreset(p), p.src, p.dst, p.name);
    if (p.select) this.secRouter = p.select;
    this.setHash(`#scenario=${key}`);
    this.$('scenarioSelect').value = key;
    this.$('scenarioCard').hidden = false;
    this.$('steps').replaceChildren(...p.steps.map(([text]) => { const li = document.createElement('li'); li.textContent = text; return li; }));
    this.$('hint').textContent = 'Click a packet to inspect it. Right-click a node or link for security actions.';
    this.showTab('security');
    this.refresh();
    const card = this.$('scenarioCard');
    this.renderer.reserved = [{ x: card.offsetLeft + card.offsetWidth / 2, y: card.offsetTop + card.offsetHeight / 2, hw: card.offsetWidth / 2, hh: card.offsetHeight / 2 }];
  }
  leaveScenario() {
    if (!this.scenario) return;
    this.scenario = null;
    this.renderer.reserved = [];
    this.setTool('select');
    this.setHash('');
    this.$('scenarioSelect').value = '';
    this.$('scenarioCard').hidden = true;
  }
  setHash(hash) {
    try { history.replaceState(null, '', hash || location.pathname + location.search); } catch { /* not allowed in some sandboxes */ }
  }
  /** False, with a notice, while a read-only scenario is open. */
  editable() {
    if (!this.scenario) return true;
    this.toast('info', 'This scenario is read-only. Choose Edit a copy to change it.');
    return false;
  }
  updateSteps() {
    if (!this.scenario) return;
    const { steps } = SCENARIOS[this.scenario.key], { done } = this.scenario, items = this.$('steps').children;
    steps.forEach(([, test], i) => {
      if (done[i] || (i && !done[i - 1]) || !test(this.sim, this)) return;
      done[i] = true;
      items[i].className = 'done';
      if (done.every(Boolean)) this.toast('ok', 'Scenario complete');
    });
  }
  async copyLink() {
    const url = `${location.href.split('#')[0]}#scenario=${this.scenario.key}`;
    try { await navigator.clipboard.writeText(url); this.toast('ok', 'Scenario link copied'); }
    catch { this.toast('info', `Copy this link: ${url}`); }
  }

  loadTopology(topo, src, dst, name) {
    this.closeCard();
    this.view.selected = this.view.hover = null;
    this.secRouter = this.secLink = null;
    this.renderer.effects = [];
    this.renderer.shields.clear();
    this.$('topoName').textContent = name;
    this.sim.load(topo, src, dst);
    const path = this.sim.path;
    this.log('ok', `Loaded ${name}${path ? ` → Routed via ${path.slice(1, -1).join('-') || 'direct link'}` : ''}`);
    this.refresh();
  }
  exportJSON() {
    this.guard('Export', () => {
      const { sim } = this;
      const data = { app: 'NetSim', version: 2, name: this.$('topoName').textContent, source: sim.src, destination: sim.dst, ...sim.topo.toJSON() };
      const a = document.createElement('a');
      a.href = URL.createObjectURL(new Blob([JSON.stringify(data, null, 2)], { type: 'application/json' }));
      a.download = 'netsim-topology.json';
      a.click();
      setTimeout(() => URL.revokeObjectURL(a.href), 1000);
      this.toast('ok', 'Topology exported');
    });
  }
  /** Size is checked before reading, content by parseTopology. */
  async importJSON(input) {
    const file = input.files[0];
    input.value = '';
    if (!file) return;
    try {
      if (file.size > LIMITS.fileBytes) throw new RangeError(`The file is larger than ${LIMITS.fileBytes / 1024} KB`);
      const { topo, src, dst, name } = parseTopology(await file.text());
      this.leaveScenario();
      this.markPreset(null);
      this.loadTopology(topo, src, dst, name);
      this.toast('ok', `Imported ${topo.nodes.size} nodes and ${topo.links.size} links`);
      if (src && dst && !this.sim.path) this.toast('warn', `${dst} is unreachable from ${src} in this topology`);
    } catch (err) {
      const why = err instanceof RangeError ? err.message : 'the file could not be read';
      this.toast('bad', `Import rejected: ${why}`);
      this.log('bad', `Import rejected: ${why}`);
    }
  }

  /* ---------- Security panel ---------- */

  showTab(name) {
    document.querySelectorAll('.tab').forEach((b) => b.setAttribute('aria-selected', b.dataset.tab === name));
    document.querySelector('.left').dataset.view = name;
    this.paintFrames();
  }

  bindSecurity() {
    const { $, sim } = this;
    const on = (id, ev, fn) => $(id).addEventListener(ev, fn);
    document.querySelectorAll('.tab').forEach((b) => b.addEventListener('click', () => this.showTab(b.dataset.tab)));
    on('scenarioSelect', 'change', (e) => (Object.hasOwn(SCENARIOS, e.target.value) ? this.loadScenario(e.target.value) : this.loadPreset('mesh')));
    on('copyLink', 'click', () => this.copyLink());
    on('editCopy', 'click', () => { this.leaveScenario(); this.toast('info', 'You are now editing a copy'); });

    on('floodRate', 'input', (e) => { $('floodRateOut').textContent = `${e.target.value} Mbps`; this.fillTrack(e.target); });
    on('floodBtn', 'click', () => this.toggleFlood());
    on('secRouter', 'change', (e) => { this.secRouter = e.target.value; this.view.selected = sim.topo.nodes.get(e.target.value) || null; this.refresh(); });
    on('secLink', 'change', (e) => { this.secLink = e.target.value; this.view.selected = sim.topo.links.get(e.target.value) || null; this.refresh(); });
    on('scrub', 'change', (e) => { const r = this.router(); if (r) sim.setScrub(r, e.target.checked); this.refresh(); });
    on('limiter', 'change', (e) => this.setLimiter(e.target.checked));
    on('tls', 'change', (e) => { const l = this.link(); if (l) sim.setTls(l, e.target.checked); this.refresh(); });
    on('tap', 'change', (e) => { const l = this.link(); if (l) sim.setTap(l, e.target.checked); this.refresh(); });
    on('ruleAction', 'change', (e) => { $('ruleRate').disabled = e.target.value !== 'LIMIT'; });
    on('ruleForm', 'submit', (e) => { e.preventDefault(); this.submitRule(); });
    on('ttl', 'change', () => { const v = this.readNumber('ttl', 'TTL'); if (v !== null) sim.ttl = v; else $('ttl').value = sim.ttl; });
    on('loop', 'change', (e) => {
      if (!sim.setLoop(e.target.checked)) this.toast('warn', 'A loop needs two linked routers on the active route');
      this.refresh();
    });
    on('cardClose', 'click', () => this.closeCard());
    this.fillTrack($('floodRate'));
  }

  /** Router and link the Security panel is working on. */
  router() { return this.sim.topo.nodes.get(this.secRouter) || null; }
  link() { return this.sim.topo.links.get(this.secLink) || null; }

  /** Attackers named by the flood form: one host, or all but the source. */
  attackers() {
    const v = this.$('floodSrc').value, { sim } = this;
    if (v !== '*') return sim.topo.nodes.has(v) ? [v] : [];
    return [...sim.topo.nodes.values()].filter((n) => n.type === 'host' && n.id !== sim.src).map((n) => n.id);
  }
  toggleFlood(host) {
    const { $, sim } = this;
    const from = host ? [host] : this.attackers(), live = from.filter((h) => sim.floods.has(h));
    if (!host && sim.floods.size) [...sim.floods.keys()].forEach((h) => sim.setFlood(h, false));
    else if (live.length) live.forEach((h) => sim.setFlood(h, false));
    else {
      const dst = $('floodDst').value;
      if (!from.length) this.toast('warn', 'Add a second host to attack from, or pick one in the list');
      else if (!sim.topo.nodes.has(dst)) this.toast('warn', 'Add a server to attack first');
      for (const h of from) if (sim.topo.nodes.has(dst)) sim.setFlood(h, true, { dst, type: $('floodType').value, rate: +$('floodRate').value });
    }
    this.refresh();
  }
  setLimiter(on) {
    const { sim } = this, r = this.router();
    if (r && on) {
      const proto = this.$('floodType').value;
      if (!sim.addRule(r, { action: 'LIMIT', proto, src: 'any', dst: 'any', rate: 20 }, true)) this.toast('warn', `A router can hold ${LIMITS.rules} rules`);
    } else if (r) r.acl.filter((x) => x.quick).forEach((x) => sim.removeRule(r, x));
    this.refresh();
  }
  submitRule() {
    const { $, sim } = this, r = this.router();
    if (!r) return this.toast('warn', 'Add a router first');
    const action = $('ruleAction').value;
    const rate = action === 'LIMIT' ? this.readNumber('ruleRate', 'Rate') : 0;
    if (rate === null) return;
    const spec = { action, proto: $('ruleProto').value, src: $('ruleSrc').value, dst: $('ruleDst').value, rate };
    if (r.acl.some((x) => ruleText(x) === ruleText(spec))) return this.toast('info', 'That rule already exists');
    if (!sim.addRule(r, spec)) this.toast('warn', `A router can hold ${LIMITS.rules} rules`);
    this.refresh();
  }

  /** Rebuilds the security controls after a user action. */
  refreshSecurity(ids) {
    const { $, sim } = this, { nodes, links } = sim.topo, sel = this.view.selected;
    if (sel?.dirs) this.secLink = sel.id; else if (sel?.type === 'router') this.secRouter = sel.id;
    const routers = ids.filter((id) => nodes.get(id).type === 'router'), hosts = ids.filter((id) => nodes.get(id).type === 'host');
    const servers = ids.filter((id) => nodes.get(id).type === 'server');
    if (!nodes.has(this.secRouter)) this.secRouter = sim.path?.find((id) => nodes.get(id).type === 'router') || routers[0] || '';
    if (!links.has(this.secLink)) this.secLink = links.keys().next().value || '';
    const fill = (id, options, value) => {
      const el = $(id), keep = value ?? el.value;
      el.replaceChildren(...options.map(([v, text]) => new Option(text, v)));
      el.value = options.some(([v]) => v === keep) ? keep : options[0]?.[0] ?? '';
    };
    const same = (list) => list.map((id) => [id, id]);
    fill('floodSrc', [['*', 'Other hosts'], ...same(hosts)], sel?.type === 'host' ? sel.id : undefined);
    fill('floodDst', same(servers.length ? servers : hosts));
    fill('ruleSrc', [['any', 'Any source'], ...same(ids)]);
    fill('ruleDst', [['any', 'Any dest.'], ...same(ids)]);
    fill('secRouter', same(routers), this.secRouter);
    fill('secLink', [...links.values()].map((l) => [l.id, `${l.a}-${l.b}`]), this.secLink);
    const r = this.router(), l = this.link();
    for (const [id, item, value] of [['scrub', r, r?.scrub], ['limiter', r, r?.acl.some((x) => x.quick)], ['tls', l, l?.tls], ['tap', l, l?.tapped]]) {
      $(id).disabled = !item;
      $(id).checked = !!value;
    }
    $('loop').checked = !!sim.loop;
    const live = sim.floods.size > 0;
    $('floodText').textContent = live ? 'Stop Flood' : 'Launch Flood';
    $('floodBtn').classList.toggle('on', live);
    this.hits = [];
    $('rules').replaceChildren(...(r?.acl || []).map((rule) => {
      const li = document.createElement('li'), text = document.createElement('span'), hits = document.createElement('b'), x = document.createElement('button');
      text.textContent = ruleText(rule);
      x.textContent = '×';
      x.setAttribute('aria-label', `Remove rule ${ruleText(rule)}`);
      x.addEventListener('click', () => { sim.removeRule(r, rule); this.refresh(); });
      li.append(text, hits, x);
      this.hits.push([rule, hits]);
      return li;
    }));
    $('noRules').hidden = !!r?.acl.length;
  }

  /** Live security figures. */
  updateSecurity() {
    const { $, sim } = this, a = sim.tally.attack, n = (v) => v.toLocaleString('en-US');
    $('aSent').textContent = n(a.sent);
    $('aHit').textContent = n(a.delivered);
    $('aBlocked').textContent = n(a.blocked);
    const target = $('floodDst').value;
    $('aBacklog').textContent = `${sim.topo.nodes.has(target) ? sim.halfOpen(target).length : 0}/${SYN_BACKLOG}`;
    for (const [rule, el] of this.hits) el.textContent = n(rule.hits);
    if ($('loop').checked !== !!sim.loop) $('loop').checked = !!sim.loop;
  }

  /* ---------- Packet inspector ---------- */

  openCard(p) {
    const resume = this.card ? this.card.resume : this.running;
    this.card = { packet: p, resume, link: p.link };
    this.view.packet = p;
    this.setRunning(false);
    this.$('card').hidden = false;
    this.updateCard();
  }
  /** Closing resumes the simulation if opening the card paused it. */
  closeCard() {
    if (!this.card) return;
    const { resume } = this.card;
    this.card = this.view.packet = null;
    this.$('card').hidden = true;
    if (resume && !this.running) this.setRunning(true);
  }
  updateCard() {
    if (!this.card) return;
    const { $ } = this, p = this.card.packet, link = p.link, r = this.renderer;
    const ended = p.done ? 'Delivered' : p.dead ? { overflow: 'Dropped: queue full', cut: 'Lost: link cut', noroute: 'Dropped: no route', blocked: 'Blocked by firewall', ttl: 'Dropped: TTL expired' }[p.dead] : null;
    const set = (id, text) => { if ($(id).textContent !== text) $(id).textContent = text; };
    set('cId', `Packet #${p.id}`);
    set('cState', ended || (p.cls === 'attack' ? 'Attack traffic' : `On ${link.a}-${link.b}`));
    set('cSrc', p.src);
    set('cDst', p.dst);
    set('cProto', p.syn ? 'TCP (SYN)' : p.proto);
    set('cTtl', String(p.ttl));
    set('cEnc', link.tls ? 'Yes (TLS)' : 'No');
    $('cEnc').className = link.tls ? 'yes' : 'no';
    set('cBody', payloadOn(p, link));
    const card = $('card'), at = ended ? r.lastPos || { x: 0, y: 0 } : r.packetPos(p), w = card.offsetWidth, h = card.offsetHeight;
    const x = at.x + 28 + w > r.w ? at.x - w - 28 : at.x + 28;
    card.style.left = `${clamp(x, 6, Math.max(6, r.w - w - 6))}px`;
    card.style.top = `${clamp(at.y - h / 2, 6, Math.max(6, r.h - h - 4.6 * rem()))}px`;
  }

  /* ---------- Canvas input ---------- */
  selectedLink() { const s = this.view.selected; return s && s.dirs ? s : null; }
  selectedNode() { const s = this.view.selected; return s && !s.dirs ? s : null; }

  bindCanvas() {
    const cv = this.$('net'), r = this.renderer, v = this.view;
    const pos = (e) => { const b = cv.getBoundingClientRect(); return { x: e.clientX - b.left, y: e.clientY - b.top }; };

    cv.addEventListener('pointerdown', (e) => {
      this.closeMenu();
      if (e.button !== 0) return;
      const { x, y } = pos(e), node = r.nodeAt(x, y);
      const packet = !node && this.tool === 'select' && !e.shiftKey ? r.packetAt(x, y) : null;
      if (packet) return this.openCard(packet);
      this.closeCard();
      const link = node ? null : r.linkAt(x, y);
      if (this.tool === 'delete') return this.remove(node || link);
      if (this.tool === 'toggle') { if (link) this.toggleLink(link); return; }
      v.selected = node || link;
      if (node && !this.scenario) {
        const linking = this.tool !== 'select' || e.shiftKey;
        this.drag = { node, linking, x0: x, y0: y, home: { x: node.x, y: node.y }, moved: false };
        cv.setPointerCapture(e.pointerId);
      } else if (!node && !link && NODE_PREFIX[this.tool]) {
        this.addNode(this.tool, x, y);
      }
      this.refresh();
    });

    cv.addEventListener('pointermove', (e) => {
      const { x, y } = pos(e), d = this.drag;
      if (!d) {
        const node = r.nodeAt(x, y), packet = !node && this.tool === 'select' && r.packetAt(x, y);
        v.hover = node || (packet ? null : r.linkAt(x, y));
        if (this.tool === 'select') cv.style.cursor = packet || v.hover?.dirs || (node && this.scenario) ? 'pointer' : node ? 'grab' : 'default';
        return;
      }
      if (!d.moved && Math.hypot(x - d.x0, y - d.y0) < 4) return;
      d.moved = true;
      v.target = r.nodeAt(x, y, d.node);
      if (d.linking) v.draft = { from: d.node, x, y };
      else Object.assign(d.node, r.toUnit(x, y));
    });

    const finish = (e) => {
      const d = this.drag;
      if (!d) return;
      const target = v.target;
      this.drag = v.draft = v.target = null;
      if (target && d.moved && e.type === 'pointerup') {
        if (!d.linking) Object.assign(d.node, d.home);     // dropped on a node: snap back, link instead
        this.addLink(d.node.id, target.id);
      }
      this.refresh();
    };
    cv.addEventListener('pointerup', finish);
    cv.addEventListener('pointercancel', finish);
    cv.addEventListener('pointerleave', () => { v.hover = null; });

    cv.addEventListener('dblclick', (e) => {
      const { x, y } = pos(e);
      if (this.tool === 'delete' || this.tool === 'toggle' || r.nodeAt(x, y) || r.packetAt(x, y) || r.linkAt(x, y)) return;
      this.addNode(this.addType, x, y);
    });
    cv.addEventListener('contextmenu', (e) => {
      e.preventDefault();
      const { x, y } = pos(e), item = r.nodeAt(x, y) || r.linkAt(x, y);
      if (item) { v.selected = item; this.refresh(); this.openMenu(item, e.clientX, e.clientY); }
    });
    document.addEventListener('pointerdown', (e) => { if (!this.$('menu').contains(e.target)) this.closeMenu(); });
  }

  bindKeys() {
    document.addEventListener('keydown', (e) => {
      if (e.key === 'Escape') { this.closeMenu(); this.closeCard(); this.view.selected = null; this.setTool('select'); this.refresh(); return; }
      if (e.ctrlKey || e.metaKey || e.altKey || e.target.closest('input, select, dialog')) return;
      if (e.key === ' ' && !e.target.closest('button')) { e.preventDefault(); this.setRunning(!this.running); }
      else if (e.key === 'Delete' || e.key === 'Backspace') this.remove(this.view.selected);
      else if (TOOL_KEYS[e.key.toLowerCase()]) this.setTool(TOOL_KEYS[e.key.toLowerCase()]);
    });
  }

  addNode(type, px, py) {
    if (!this.editable()) return;
    if (this.sim.topo.nodes.size >= LIMITS.nodes) return this.toast('warn', `The limit is ${LIMITS.nodes} nodes`);
    const u = this.renderer.toUnit(px, py);
    this.view.selected = this.sim.addNode(type, u.x, u.y);
    this.refresh();
  }
  addLink(a, b) {
    if (!this.editable()) return;
    if (this.sim.topo.links.size >= LIMITS.links) return this.toast('warn', `The limit is ${LIMITS.links} links`);
    const { bw, lat, buf } = this.defaults;
    const link = this.sim.addLink(a, b, bw, lat, buf);
    if (link) this.view.selected = link;
    else this.toast('info', `${a} and ${b} are already linked`);
  }
  toggleLink(link) { if (this.editable()) this.sim.setLinkUp(link, !link.up); this.refresh(); }
  remove(item) {
    if (!item || !this.editable()) return;
    if (item.dirs) this.sim.removeLink(item); else this.sim.removeNode(item.id);
    this.view.selected = this.view.hover = null;
    this.refresh();
  }

  openMenu(item, x, y) {
    const menu = this.$('menu');
    const { sim } = this, edit = !this.scenario, open = (fn) => () => { this.showTab('security'); fn(); this.refresh(); };
    const actions = item.dirs ? [
      edit && [item.up ? 'Cut link (outage)' : 'Restore link', () => this.toggleLink(item)],
      [item.tls ? 'Make plaintext (HTTP)' : 'Encrypt with TLS', open(() => sim.setTls(item, !item.tls))],
      [item.tapped ? 'Remove tap' : 'Mark as compromised (tap)', open(() => sim.setTap(item, !item.tapped))],
      edit && ['Delete link', () => this.remove(item), true],
    ] : [
      edit && ['Set as source', () => this.setFlow(item.id, sim.dst)],
      edit && ['Set as destination', () => this.setFlow(sim.src, item.id)],
      item.type === 'router' && ['Firewall rules', open(() => {})],
      item.type === 'router' && [`Turn ${item.scrub ? 'off' : 'on'} DDoS scrubbing`, open(() => sim.setScrub(item, !item.scrub))],
      item.type === 'host' && [sim.floods.has(item.id) ? 'Stop flood' : 'Launch flood from here', open(() => this.toggleFlood(item.id)), !sim.floods.has(item.id)],
      edit && [`Delete ${item.id}`, () => this.remove(item), true],
    ];
    const title = document.createElement('b');
    title.textContent = item.dirs ? `Link ${item.a}-${item.b}` : item.id;
    menu.replaceChildren(title, ...actions.filter(Boolean).map(([text, fn, danger]) => {
      const b = document.createElement('button');
      b.textContent = text;
      b.setAttribute('role', 'menuitem');
      if (danger) b.className = 'danger';
      b.addEventListener('click', () => { this.closeMenu(); fn(); });
      return b;
    }));
    menu.hidden = false;
    menu.style.left = `${Math.min(x, innerWidth - menu.offsetWidth - 8)}px`;
    menu.style.top = `${Math.min(y, innerHeight - menu.offsetHeight - 8)}px`;
  }
  closeMenu() { this.$('menu').hidden = true; }

  /* ---------- Panels ---------- */

  /** Updates controls that change only after user actions. */
  refresh() {
    const { $, sim } = this, link = this.selectedLink();
    const s = link || this.defaults;
    $('linkTitle').textContent = link ? `${link.a}-${link.b}` : 'New links';
    $('linkBw').value = s.bw; $('linkLat').value = s.lat; $('linkBuf').value = s.buf;
    $('topoInfo').textContent = `${sim.topo.nodes.size} Nodes • ${sim.topo.links.size} Links`;
    const order = { host: 0, server: 1, router: 2 };
    const ids = [...sim.topo.nodes.values()].sort((a, b) => order[a.type] - order[b.type] || a.id.localeCompare(b.id, undefined, { numeric: true })).map((n) => n.id);
    for (const [id, value] of [['srcSelect', sim.src], ['dstSelect', sim.dst]]) {
      $(id).replaceChildren(...(value ? [] : [new Option('None', '')]), ...ids.map((n) => new Option(n, n)));
      $(id).value = value || '';
      $(id).disabled = !!this.scenario;
    }
    this.refreshSecurity(ids);
    this.update();
  }

  /** Updates live figures. Called about 8 times a second by the main loop. */
  update() {
    const { $, sim } = this, st = sim.stats, hist = sim.history;
    const n = (v) => v.toLocaleString('en-US');
    const sec = Math.floor(this.elapsed / 1000);
    $('clock').textContent = [sec / 3600, (sec / 60) % 60, sec % 60].map((v) => String(Math.floor(v)).padStart(2, '0')).join(':');
    $('simClock').textContent = `${(sim.now / 1000).toFixed(3)} s`;
    $('mSent').textContent = n(st.sent);
    $('mDelivered').textContent = n(st.delivered);
    $('mDropped').textContent = n(sim.dropped);
    $('mLoss').textContent = `(${(sim.lossRate * 100).toFixed(1)}%)`;
    $('mLat').textContent = sim.avgLatency == null ? '–' : `${sim.avgLatency.toFixed(1)} ms`;
    this.trend('tSent', 'offered', true);
    this.trend('tDelivered', 'delivered', true);
    this.trend('tLat', 'latency', false);
    $('mCost').textContent = sim.path ? `${sim.routeCost} ms` : '–';
    $('mPath').textContent = sim.path ? sim.path.join(' → ') : sim.loop ? `Routing loop: ${sim.loop.a} ⇄ ${sim.loop.b}` : sim.src && sim.dst ? 'No route available' : 'Pick a source and a destination';
    $('oDelivered').textContent = n(st.delivered);
    $('oFlight').textContent = n(st.live);
    $('oOverflow').textContent = n(st.overflow);
    $('oRoute').textContent = n(st.cut + st.noroute);
    $('oBlocked').textContent = n(st.blocked);
    $('oTtl').textContent = n(st.ttl);

    const peak = Math.max(1, ...hist.map((s) => s.latency || 0));
    lineChart($('chartPerf'), hist, [
      { of: (s) => s.loss, color: COLOR.red, marks: 20 },
      { of: (s) => (s.latency == null ? null : (s.latency / peak) * 100), color: COLOR.gold, marks: 20 },
      { of: (s) => s.load, color: '#1fd6f5', marks: 20 },
    ], { max: 100, unit: '%' });
    lineChart($('chartCwnd'), hist, [
      { of: (s) => s.cwnd, color: '#d04bff', fill: 'rgba(170,50,255,.65)', marks: 20 },
      { of: (s) => s.ssthresh, color: '#c9b8ea', dash: [4, 4] },
    ], { floor: 10, empty: 'Turn on TCP Slow Start and Stream' });

    const ended = st.delivered + sim.dropped, ok = 1 - sim.lossRate;
    const pct = !ended ? '–' : ok === 1 ? '100%' : `${(ok * 100).toFixed(1)}%`;
    const grade = !ended ? ['Waiting', '#a9bbd8'] : ok >= .9 ? ['Excellent', '#3dff74'] : ok >= .75 ? ['Good', '#b8f542'] : ok >= .5 ? ['Fair', COLOR.gold] : ['Poor', '#ff6b7b'];
    ringChart($('chartDonut'), [[st.delivered, COLOR.green], [st.live, '#1fd6f5'], [st.overflow, COLOR.red], [st.cut + st.noroute, COLOR.gold], [st.blocked, '#5b8cff'], [st.ttl, COLOR.violet]], pct, null, .95);
    ringChart($('chartHealth'), ended ? [[ok, grade[1]], [sim.lossRate, '#5a1020']] : [], pct, grade, .5);
    sparkline($('chartSpark'), hist.map((s) => s.delivered));
    this.renderer.drawMap($('map'));
    this.updateInspector();
    this.updateSecurity();
    this.updateSteps();

    if (this.logDirty) {
      this.logDirty = false;
      $('log').replaceChildren(...this.entries.map(({ kind, text, time }) => {
        const li = document.createElement('li'), t = document.createElement('time'), s = document.createElement('span');
        li.className = kind; t.textContent = time; s.textContent = text;
        li.append(t, s);
        return li;
      }));
    }
  }

  /** Change of a rate or latency against the previous 25 samples. */
  trend(id, key, upIsGood) {
    const h = this.sim.history, el = this.$(id);
    const mean = (a) => { const v = a.map((s) => s[key]).filter((x) => x != null); return v.length ? v.reduce((x, y) => x + y, 0) / v.length : 0; };
    const now = mean(h.slice(-25)), before = h.length >= 50 ? mean(h.slice(-50, -25)) : 0;
    const d = before ? Math.round((now / before - 1) * 100) : null;
    el.textContent = d == null ? '' : d === 0 ? 'Steady' : `${d > 0 ? '↑ +' : '↓ '}${d}%`;
    el.className = !d ? '' : d > 0 === upIsGood ? 'good' : 'poor';
  }

  /** Every node's routing table, for the View All dialog. */
  fillTables() {
    const { sim } = this;
    this.$('tablesBody').replaceChildren(...[...sim.topo.nodes.keys()].map((id) => {
      const box = document.createElement('section'), h = document.createElement('h3'), t = document.createElement('table');
      h.textContent = id;
      const line = (cells, tag) => { const tr = t.insertRow(); cells.forEach((x) => { const el = document.createElement(tag); el.textContent = x; tr.append(el); }); };
      line(['Destination', 'Next Hop', 'Cost'], 'th');
      for (const dest of sim.topo.nodes.keys()) {
        if (dest === id) continue;
        const e = sim.tables.get(id)?.get(dest);
        line([dest, sim.nextHop(id, dest) || '–', e ? e.cost : '∞'], 'td');
      }
      box.append(h, t);
      return box;
    }));
  }

  /** Link selected: its counters. Otherwise: the routing table of a node. */
  updateInspector() {
    const { $, sim } = this, link = this.selectedLink();
    const row = (cells, tag = 'td', cls = '') => {
      const tr = document.createElement('tr');
      tr.className = cls;
      for (const [text, c] of cells) { const el = document.createElement(tag); el.textContent = text; el.className = c || ''; tr.append(el); }
      return tr;
    };
    const show = (title, sub, rows) => { $('inspTitle').textContent = title; $('inspSub').textContent = sub; $('inspTable').replaceChildren(...rows); };

    if (link) {
      const [f, b] = link.dirs;
      const state = !link.up ? 'Down (simulated outage)' : `${link.tls ? 'Encrypted (TLS)' : 'Plaintext (HTTP)'}${link.tapped ? ', attacker listening' : ''}`;
      const seen = link.captures.flatMap((x) => {
        const head = row([[`${x.proto} ${x.src} → ${x.dst}`, x.tls ? 'cap-head' : 'cap-head leak']]), body = row([[x.text, x.tls ? 'cap safe' : 'cap leak']]);
        head.firstChild.colSpan = body.firstChild.colSpan = 3;
        return [head, body];
      });
      if (link.tapped) {
        const title = row([[seen.length ? 'Captured by the attacker' : 'Waiting for packets']], 'th');
        title.firstChild.colSpan = 3;
        return show(`Link ${link.a}-${link.b}`, state, [title, ...seen]);
      }
      return show(`Link ${link.a}-${link.b}`, state, [
        row([['Direction'], [`to ${link.b}`, 'num'], [`to ${link.a}`, 'num']], 'th'),
        row([['Load'], ...[f, b].map((d) => [`${Math.round(d.util * 100)}%`, 'num'])]),
        row([['Queue'], ...[f, b].map((d) => [`${d.queue.length}/${link.buf}`, 'num'])]),
        row([['Dropped'], ...[f, b].map((d) => [String(d.dropped), 'num'])]),
      ]);
    }
    const node = this.selectedNode() || sim.topo.nodes.get(sim.path?.[1]) || [...sim.topo.nodes.values()].find((n) => n.type === 'router');
    if (!node) return show('Routing Table', '', []);
    const table = sim.tables.get(node.id) || new Map(), dv = sim.dv, last = dv ? dv.rounds.length - 1 : 0;
    const rounds = Array.from({ length: last }, (_, i) => i + 1);
    const sub = !dv ? '' : dv.k < last ? `Distance vectors: round ${dv.k} of ${last}` : last ? `Converged after ${last} rounds` : '';
    const dests = [...sim.topo.nodes.keys()].filter((id) => id !== node.id).sort((a, b) => a.localeCompare(b, undefined, { numeric: true }));
    show(`Routing Table (${node.id})`, sub, [
      row([[dv ? 'Dest' : 'Destination'], ['Next Hop'], ['Cost', 'num'], ...rounds.map((k) => [`r${k}`, 'round'])], 'th'),
      ...dests.map((d) => {
        const e = table.get(d);
        // Bellman-Ford adds one column per round: the distance known at that point.
        const cols = rounds.map((k) => [k > dv.k ? '·' : String(dv.rounds[k].get(node.id).get(d)?.cost ?? '∞'), k === dv.k ? 'round live-col' : 'round']);
        const hop = sim.nextHop(node.id, d);
        return row([[d], [hop ? (hop === e?.next ? hop : `${hop} (loop)`) : '–'], [e ? String(e.cost) : '∞', 'num'], ...cols], 'td', d === sim.dst ? 'dest' : '');
      }),
    ]);
  }

  /* ========================================================================
     9. MAIN LOOP
     Each frame advances the simulation, then draws it. Panels run slower.
     ======================================================================== */
  /**
   * Error boundary. One failure clears packets and keeps the topology. If it
   * keeps failing, a known-good preset is loaded instead.
   */
  recover(failures) {
    if (failures > 3) return;
    this.toast('bad', failures === 1 ? 'Something went wrong. The simulation was reset.' : 'Still failing. A preset was loaded instead.');
    try {
      this.closeCard();
      if (failures === 1) this.sim.reset(); else this.loadPreset('mesh');
    } catch { this.setRunning(false); }
  }

  start() {
    let last = performance.now(), nextPanel = 0, failures = 0;
    const frame = (t) => {
      const dt = clamp(t - last, 0, 50);                   // no jump after a hidden tab
      last = t;
      try {
        if (this.running) { this.sim.advance(dt * this.speed * TIME_SCALE); this.elapsed += dt; }
        this.renderer.draw(this.running ? dt : 0);
        this.updateCard();
        if (t >= nextPanel) { nextPanel = t + 120; this.update(); }
        failures = 0;
      } catch (err) {
        this.recover(++failures);
      }
      requestAnimationFrame(frame);
    };
    requestAnimationFrame(frame);
  }
}

if (typeof document !== 'undefined') {
  window.netsim = new UI();                                // handy in the console
  window.netsim.start();
} else if (typeof module !== 'undefined') {
  module.exports = { Topology, Simulation, dijkstra, bellmanFord, buildPreset, PRESETS, SCENARIOS, LIMITS, parseTopology, cipherText };
}
