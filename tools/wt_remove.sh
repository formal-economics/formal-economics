#!/usr/bin/env bash
# tools/wt_remove.sh — tear down a per-unit worktree after its branch is merged.
#
# A UNIT is a lecture or a problem set (notes/parallel-workflow.md §3, §4a).
#
# Run this ONLY after the unit's branch has been merged into main by the fleet
# coordinator AND the authoritative `lake build` on main is green
# (see notes/parallel-workflow.md §4). Tearing down before merge loses work.
#
# Usage:  tools/wt_remove.sh <unit-id>
#   lecture:      tools/wt_remove.sh L04   (bare "04" also accepted, back-compat)
#   problem set:  tools/wt_remove.sh PS3
set -euo pipefail

usage() {
  cat >&2 <<'EOF'
usage: tools/wt_remove.sh <unit-id>

  L04 | 04   a lecture      -> worktree ../rubinstein-wt-L04  branch lecture/04
  PS3        a problem set  -> worktree ../rubinstein-wt-PS3  branch problemset/3
EOF
  exit 1
}

[ $# -eq 1 ] || usage

UNIT_RAW="$1"
UNIT="$(printf '%s' "$UNIT_RAW" | tr '[:lower:]' '[:upper:]')"

case "$UNIT" in
  PS[0-9]|PS[0-9][0-9])
    N="${UNIT#PS}"
    BRANCH="problemset/${N}"
    WT_NAME="rubinstein-wt-PS${N}"
    ;;
  L[0-9][0-9]|[0-9][0-9])
    NN="${UNIT#L}"
    BRANCH="lecture/${NN}"
    WT_NAME="rubinstein-wt-L${NN}"
    ;;
  *)
    echo "error: unrecognized unit id '${UNIT_RAW}'" >&2
    echo >&2
    usage
    ;;
esac

REPO="$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)"
WT="$(cd "${REPO}/.." && pwd)/${WT_NAME}"

# Drop the symlinks first so `git worktree remove` never follows them into the
# shared Mathlib cache or the book PDF.
rm -f "${WT}/.lake/packages" "${WT}/book/rubinstein.pdf" 2>/dev/null || true

git -C "$REPO" worktree remove "$WT"
echo "removed worktree: ${WT}"
echo
echo "The branch ${BRANCH} is left intact. After you have confirmed it is merged"
echo "into main, delete it with:  git -C \"${REPO}\" branch -d ${BRANCH}"
