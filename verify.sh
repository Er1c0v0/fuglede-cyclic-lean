#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build Fuglede
lake env lean Types.lean
checkfile=$(mktemp .lake/axioms.XXXXXX)
trap 'rm -f "$checkfile"' EXIT
lake env lean Audit.lean > "$checkfile"
cat "$checkfile"
diff -u Verified-axioms.txt "$checkfile"
if [ "${1:-}" = "--replay" ]; then
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake env leanchecker --verbose Fuglede FugledeCyclic
fi
