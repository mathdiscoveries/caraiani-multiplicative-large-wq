#!/bin/sh
# Full-range witness search of Proposition 16 below P*(q) for all ten values of q.
# Compiles certificates/check_witnesses_full.c in a temporary folder,
# runs one process per q in parallel, checks every worker's exit status,
# and prints the ten result lines in order of q. Run from the paper folder:
#   sh certificates/run_witnesses_full.sh > certificates/check_witnesses_full.out
set -e
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cc -O2 -o "$dir/check_witnesses_full" certificates/check_witnesses_full.c
qs="3 5 7 11 13 17 19 23 29 31"
pids=""
for q in $qs; do
  "$dir/check_witnesses_full" "$q" > "$dir/q$q.out" &
  pids="$pids $q:$!"
done
failed=0
for entry in $pids; do
  q=${entry%%:*}
  pid=${entry#*:}
  status=0
  wait "$pid" || status=$?
  if [ "$status" -ne 0 ]; then
    echo "check_witnesses_full failed for q=$q (exit $status)" >&2
    failed=1
  fi
done
if [ "$failed" -ne 0 ]; then
  exit 1
fi
for q in $qs; do
  test -s "$dir/q$q.out"
  cat "$dir/q$q.out"
done
