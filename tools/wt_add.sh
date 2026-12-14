#!/usr/bin/env bash
# tools/wt_add.sh — create a per-unit git worktree for parallel formalization.
#
# A UNIT is a lecture or a problem set (notes/parallel-workflow.md §2–§3, §4a).
#
# WHY. One worktree = one unit track = one physically isolated working copy on
# disk. That physical separation — not merely "a different subagent" — is what
# guarantees two units' statement-smiths / provers never touch the same file
# (see notes/parallel-workflow.md §2–§3). The heavy Mathlib build cache
# (.lake/packages, ~7 GB, byte-for-byte identical across worktrees at the same
# Mathlib rev) is SHARED by symlink, so spinning up a new track does NOT
# re-download or recompile Mathlib; each worktree keeps its own small
# .lake/build for our own Rubinstein library.
#
# Usage:  tools/wt_add.sh <unit-id>
#   lecture:      tools/wt_add.sh L04   (bare "04" also accepted, back-compat)
#                 -> branch lecture/04      worktree ../rubinstein-wt-L04
#   problem set:  tools/wt_add.sh PS3
#                 -> branch problemset/3    worktree ../rubinstein-wt-PS3
#
# The unit id also fixes WHICH MANAGER the fleet coordinator dispatches, and that
# is mechanical, never a judgment (CLAUDE.md red line 15):
#   lecture     -> lecture-orchestrator      runs notes/workflow.md
#   problem set -> problem-set-orchestrator  runs notes/problem-workflow.md
set -euo pipefail

usage() {
  cat >&2 <<'EOF'
usage: tools/wt_add.sh <unit-id>

  L04 | 04   a lecture      -> branch lecture/04    worktree ../rubinstein-wt-L04
  PS3        a problem set  -> branch problemset/3  worktree ../rubinstein-wt-PS3

A lecture number is two digits. A problem set is always PSN (there is no bare form).
EOF
  exit 1
}

[ $# -eq 1 ] || usage

UNIT_RAW="$1"
# Normalize case so `ps3` / `l04` work too.
UNIT="$(printf '%s' "$UNIT_RAW" | tr '[:lower:]' '[:upper:]')"

case "$UNIT" in
  PS[0-9]|PS[0-9][0-9])
    N="${UNIT#PS}"
    UNIT_ID="PS${N}"
    BRANCH="problemset/${N}"
    WT_NAME="rubinstein-wt-PS${N}"
    KIND="problem set ${N}"
    MANAGER="problem-set-orchestrator"
    MANUAL="notes/problem-workflow.md"
    ;;
  L[0-9][0-9]|[0-9][0-9])
    NN="${UNIT#L}"
    UNIT_ID="L${NN}"
    BRANCH="lecture/${NN}"
    WT_NAME="rubinstein-wt-L${NN}"
    KIND="lecture ${NN}"
    MANAGER="lecture-orchestrator"
    MANUAL="notes/workflow.md"
    ;;
  *)
    echo "error: unrecognized unit id '${UNIT_RAW}'" >&2
    echo >&2
    usage
    ;;
esac

REPO="$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)"
# sibling of the repo, absolute & normalized (no trailing '..' in the path)
WT="$(cd "${REPO}/.." && pwd)/${WT_NAME}"

# main's Mathlib cache must exist before we can share it.
if [ ! -d "${REPO}/.lake/packages" ]; then
  echo "error: ${REPO}/.lake/packages not found — build the main checkout first (run: lake build)." >&2
  exit 1
fi

# refuse to clobber an existing worktree.
if git -C "$REPO" worktree list --porcelain | grep -qx "worktree ${WT}"; then
  echo "error: a worktree already exists at ${WT}" >&2
  exit 1
fi

# refuse to clobber an existing branch (a half-finished earlier track is not debris
# to overwrite — notes/parallel-workflow.md §11.2: on contact, freeze and report).
if git -C "$REPO" show-ref --verify --quiet "refs/heads/${BRANCH}"; then
  echo "error: branch ${BRANCH} already exists — is that track still live?" >&2
  echo "       Do not clobber it; report up (notes/parallel-workflow.md §11.2)." >&2
  exit 1
fi

git -C "$REPO" worktree add -b "$BRANCH" "$WT" main

# Share the read-only Mathlib build cache; keep a private (empty) build dir.
mkdir -p "${WT}/.lake"
ln -s "${REPO}/.lake/packages" "${WT}/.lake/packages"

# The book PDF is gitignored (copyright) so a fresh worktree lacks it, but the
# extractor / statement-smith need it — symlink it in.
if [ -f "${REPO}/book/rubinstein.pdf" ] && [ ! -e "${WT}/book/rubinstein.pdf" ]; then
  ln -s "${REPO}/book/rubinstein.pdf" "${WT}/book/rubinstein.pdf"
fi

echo "created worktree : ${WT}"
echo "        unit     : ${KIND}   (unit id ${UNIT_ID})"
echo "        branch   : ${BRANCH}"
echo "        manager  : ${MANAGER}   (runs ${MANUAL})"
echo "        Mathlib  : shared via .lake/packages symlink (no rebuild)"
echo "        book PDF : symlinked in"
echo
echo "Next: dispatch ONE ${MANAGER}, giving it this absolute worktree path."
echo "Every worker it dispatches must use absolute paths INTO this worktree, and"
echo "every 'lake build' must run inside it (notes/parallel-workflow.md §3)."
echo "The manager is fixed by the unit kind — never a choice (CLAUDE.md red line 15)."
