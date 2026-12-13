#!/usr/bin/env bash
# Download every problem sheet listed in this directory from its original source.
#
# Each collection carries a SOURCES.txt of "<local filename><TAB><url>" lines; this
# script walks them and fetches anything missing. Run it after a fresh clone if the
# PDFs are not committed, or to verify that the upstream sources are still live.
#
#   ./fetch.sh          download anything missing
#   ./fetch.sh --check  report which URLs still resolve, download nothing
set -uo pipefail
cd "$(dirname "$0")"
check_only=0
[ "${1:-}" = "--check" ] && check_only=1
fail=0
for src in */SOURCES.txt; do
  dir=$(dirname "$src")
  while IFS=$'\t' read -r name url; do
    [ -z "${name:-}" ] && continue
    if [ "$check_only" = 1 ]; then
      code=$(curl -sIL -o /dev/null -w '%{http_code}' "$url")
      printf '%-6s %s/%s\n' "$code" "$dir" "$name"
      [ "$code" = 200 ] || fail=1
    elif [ ! -f "$dir/$name" ]; then
      echo "fetching $dir/$name"
      curl -fsSL -o "$dir/$name" "$url" || { rm -f "$dir/$name"; fail=1; }
    fi
  done < "$src"
done
exit $fail
