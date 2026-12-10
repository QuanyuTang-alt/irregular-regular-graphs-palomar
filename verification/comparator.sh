#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
config=$(mktemp "${TMPDIR:-/tmp}/irregular-palomar.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json, sys
from pathlib import Path
path, prefix = map(Path, sys.argv[1:])
cfg = json.loads(Path('comparator.json').read_text())
assert 'external_kernels' not in cfg
cfg.pop('enable_nanoda', None)
cfg['external_kernels'] = {
    'nanoda': [str(prefix / 'bin' / 'nanoda_bin')],
    'con-ron': [str(prefix / 'bin' / 'con-ron')],
}
path.write_text(json.dumps(cfg))
PY
lake comparator --config "$config"
