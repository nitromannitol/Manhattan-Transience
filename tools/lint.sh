#!/usr/bin/env bash
# Run the mathlib environment linters on the whole library: `tools/lint.sh fast` (docBlame,
# unusedArguments, dupNamespace, defLemma, dangerous instances and the rest) or
# `tools/lint.sh simpnf` (the slow simpNF linter). The driver imports the library from a
# temporary file outside the repository: every source file of the repository is a module,
# and a module would see the imported library through its public interface only.
set -euo pipefail
case "${1:-}" in
  fast) cmd='#lint* in Manhattan' ;;
  simpnf) cmd='#lint only simpNF in Manhattan' ;;
  *) echo "usage: tools/lint.sh fast|simpnf" >&2; exit 2 ;;
esac
dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
printf 'import Manhattan\n\n%s\n' "$cmd" > "$dir/Lint.lean"
lake env lean "$dir/Lint.lean"
