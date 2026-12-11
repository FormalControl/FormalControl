#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build ControlPaperLib
for library in ControlPaperLibAlpha Papers Conjectures ComparatorChallenges; do
  [[ -d "$library" ]] || continue
  first_source=$(find "$library" -name '*.lean' -print -quit)
  if [[ -n "$first_source" ]]; then
    lake build "$library"
  fi
done
