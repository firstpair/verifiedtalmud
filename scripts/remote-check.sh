#!/bin/bash
# Build a committed snapshot on a second Mac. Send no Git history, credentials,
# source cache or platform-dependent compiled files. Keep stdout for JSON.
set -euo pipefail
cd "$(dirname "$0")/.."
host=${1:-morrobay}
[[ "$host" =~ ^[A-Za-z0-9][A-Za-z0-9._@-]*$ ]] || { echo 'Expected a host alias' >&2; exit 1; }
rev=$(git rev-parse --verify --end-of-options "${2:-HEAD}^{commit}")
ssh_options=(-o BatchMode=yes -o StrictHostKeyChecking=yes -o ConnectTimeout=10)
remote=$(ssh "${ssh_options[@]}" "$host" 'umask 077; mkdir -p "$HOME/.cache/verifiedtalmud" && cd "$HOME/.cache/verifiedtalmud" && mktemp -d check.XXXXXXXX')
[[ $remote =~ ^check\.[a-zA-Z0-9]+$ ]] || exit 1
echo "Checking $rev on $host in ~/.cache/verifiedtalmud/$remote" >&2
git archive "$rev" VerifiedTalmud VerifiedTalmud.lean statements lake-manifest.json lakefile.toml lean-toolchain scripts/export.py scripts/Export.lean |
  ssh "${ssh_options[@]}" "$host" "cd ~/.cache/verifiedtalmud/$remote && tar -xf -"
ssh "${ssh_options[@]}" "$host" "cd ~/.cache/verifiedtalmud/$remote && /bin/bash -se" <<'REMOTE'
set -euo pipefail
export PATH="$HOME/.elan/bin:/usr/local/bin:/opt/homebrew/bin:$PATH"
export LEAN_NUM_THREADS=$(sysctl -n hw.logicalcpu)
echo "Using $LEAN_NUM_THREADS hardware threads on $(hostname)" >&2
lean --version >&2
python3 -c 'import sys; assert sys.version_info >= (3,10)'
start=$SECONDS
lake build VerifiedTalmud >build.log 2>&1 || { tail -60 build.log >&2; exit 1; }
echo "Build completed in $((SECONDS-start)) seconds" >&2
start=$SECONDS
# Replay the compiled modules concurrently from their imports, while the
# exporter checks each registered declaration's name, dependencies and type.
lake env leanchecker --verbose VerifiedTalmud >replay.log 2>&1 &
checker=$!
status=0
python3 scripts/export.py >results.json || status=1
wait "$checker" || { tail -60 replay.log >&2; status=1; }
[[ $status == 0 ]] || exit 1
count=$(grep -c '^replaying VerifiedTalmud' replay.log)
expected=$(find VerifiedTalmud -name '*.lean' | wc -l)
[[ "$count" -eq $((expected+1)) ]] || { echo "Unexpected replay count $count" >&2; exit 1; }
echo "Replayed $count modules and audited statements in $((SECONDS-start)) seconds" >&2
cat results.json
# Only discard our own disposable build products after a successful audit.
rm -rf .lake
REMOTE
