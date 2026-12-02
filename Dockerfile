FROM rust:1 AS build
WORKDIR /app
COPY . .
RUN cargo build --release -p vg-proxy

FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates \
    && rm -rf /var/lib/apt/lists/* \
    && useradd --system --no-create-home --shell /usr/sbin/nologin vgproxy
COPY --from=build --chown=vgproxy:vgproxy /app/target/release/vg-proxy /usr/local/bin/vg-proxy
USER vgproxy
# The airlock never needs to bind privileged ports; run read-only with a
# writable state directory mount.
EXPOSE 8547
# Orchestration health: probe GET /health from outside the container
# (the slim image ships no HTTP client; no fake in-container check).
ENTRYPOINT ["/usr/local/bin/vg-proxy"]
