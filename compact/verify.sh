#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
lake build Fuglede
lake env lean Interfaces.lean
lake env lean PowersInterfaces.lean
lake env lean Boundary.lean
scratch=$(mktemp -d .lake/verify.XXXXXX)
trap 'rm -f "$scratch/types.txt" "$scratch/axioms.txt" "$scratch/graph.txt"; rmdir "$scratch"' EXIT
lake env lean Types.lean > "$scratch/types.txt"
diff -u Verified-types.txt "$scratch/types.txt"
lake env lean Audit.lean > "$scratch/axioms.txt"
diff -u Verified-axioms.txt "$scratch/axioms.txt"
python3 check_sources.py > "$scratch/graph.txt"
diff -u ImportGraph.txt "$scratch/graph.txt"
cat "$scratch/graph.txt"
if [ "${1:-}" = "--replay" ]; then
  lake env leanchecker --verbose Fuglede
fi
