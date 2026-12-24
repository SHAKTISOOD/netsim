# NetSim

**Made by [SHAKTI SOOD](https://github.com/SHAKTISOOD)**

A network simulator that runs entirely in the browser. Build a topology, send traffic, cut links, launch attacks and watch routing, congestion control and firewalls respond.

Plain HTML, CSS and JavaScript. No libraries, no build step, no backend.

**Live demo:** https://shaktisood.github.io/netsim/

![NetSim scrubbing a SYN flood while normal traffic recovers](docs/screenshot.png)

## Try it

| Scenario | Link |
| --- | --- |
| Mitigating a DDoS flood | [Open](https://shaktisood.github.io/netsim/#scenario=ddos) |
| Securing an unencrypted link (TLS) | [Open](https://shaktisood.github.io/netsim/#scenario=tls) |

To run it locally, download the repository and open `index.html`.

## Features

**Routing and congestion**
- Dijkstra, and Bellman-Ford with round-by-round convergence
- Automatic rerouting when a link is cut or its latency changes
- Drop-tail queues with link load shown as a heatmap
- TCP handshake, slow start and congestion avoidance

**Security**
- Per-router firewall rules: block, or rate limit per source with a token bucket
- SYN and UDP floods, a server SYN backlog, and behaviour-based DDoS scrubbing
- Tapped links that show plaintext, or ciphertext once TLS is on
- TTL, injected routing loops and ICMP Time Exceeded

**Tools**
- Drag-and-drop topology editor with three presets
- Packet inspector: click any moving packet
- Live metrics, routing tables and event log
- JSON import and export

## How it works

`app.js` keeps the simulation separate from the drawing code:

- **Engine:** a discrete-event simulation driven by a priority queue. It never touches the page.
- **Renderer:** reads the engine's state and draws it on a canvas.
- **UI:** turns input into engine calls.

Imported files are treated as untrusted. Only known keys are accepted, every value is type and range checked, and files are capped at 50 nodes, 150 links and 200 KB. Text reaches the page through `textContent`, and a Content Security Policy blocks inline scripts.

## Simplifications

- One packet on screen stands for about 42 real ones, and time runs slower than real time.
- TLS is a per-link setting and its ciphertext is illustrative, not real cryptography.
- ACKs return without queueing.
- All attacks are simulated. NetSim sends no network traffic.

## Author

NetSim is made by SHAKTI SOOD ([@SHAKTISOOD](https://github.com/SHAKTISOOD)).

## Credits

Coastlines are derived from [Natural Earth](https://www.naturalearthdata.com/), which is in the public domain.
