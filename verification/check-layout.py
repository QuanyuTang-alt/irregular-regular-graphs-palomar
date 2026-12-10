"""Check the tracked snapshot's Lean sources and Comparator configuration."""

import json
import re
import subprocess
from pathlib import Path


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def first_token(source):
    source = source.removeprefix('\ufeff').lstrip()
    while True:
        if source.startswith('--'):
            source = source.partition('\n')[2].lstrip()
        elif source.startswith('/-') and not source.startswith(('/--', '/-!')):
            depth = 1
            for match in re.finditer(r'/-|-/', source[2:]):
                depth += 1 if match[0] == '/-' else -1
                if depth == 0:
                    source = source[2 + match.end():].lstrip()
                    break
            else:
                return ''
        else:
            return source


paths = subprocess.check_output(['git', 'ls-files', '--stage', '-z']).decode().split('\0')
sources = {}
for entry in filter(None, paths):
    fields, name = entry.split('\t', 1)
    mode, _, stage = fields.split()
    require(stage == '0' and mode != '160000', f'Unmerged or submodule path: {name}')
    if not name.endswith('.lean'):
        continue
    path = Path(name)
    require(mode in ('100644', '100755') and not path.is_symlink(), f'Non-regular Lean source: {name}')
    data = path.read_bytes()
    lines = data.count(b'\n') + bool(data and not data.endswith(b'\n'))
    require(lines <= 10_000, f'Lean source exceeds 10,000 lines: {name}')
    require(path.name == 'lakefile.lean' or re.match(r'module(?=\s|$|/-|--)', first_token(data.decode())),
            f'Missing Lean module header: {name}')
    sources[name] = (lines, len(data))

expected = {
    'challenge_module': 'Challenge',
    'solution_module': 'Solution',
    'theorem_names': ['CaoTangWu.exact_degree_histogram', 'CaoTangWu.degree_histogram_within_one'],
    'definition_names': [],
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
}
config = Path('comparator.json')
require(not config.is_symlink() and config.stat().st_size <= 1024 * 1024,
        'Comparator configuration must be a regular JSON file of at most 1 MiB')
require(json.loads(config.read_text()) == expected, 'Unexpected Comparator targets or configuration')
require('Solution.lean' in sources and 'Challenge.lean' in sources, 'Missing tracked Challenge or Solution')
lines, size = sources['Challenge.lean']
require(lines <= 1_000 and size <= 100 * 1024, 'Challenge exceeds the Palomar size limit')
print(f'Layout audit passed: {len(sources)} Lean sources; Challenge: {lines} lines, {size} bytes.')
