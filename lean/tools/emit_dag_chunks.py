#!/usr/bin/env python3
"""Emit bounded kernel claims and their checked recombination.

The only untrusted arithmetic here supplies target natural literals. No claim is
accepted until Lean proves it by kernel reduction on the actual public rows.
"""
import argparse
import gzip
import json
import re
from math import prod
from pathlib import Path

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("public_data", type=Path)
    p.add_argument("output_dir", type=Path)
    args = p.parse_args()
    output = args.output_dir
    with gzip.open(args.public_data / "rectangles.json.gz", "rt") as f:
        cert = json.load(f)
    src = (output / 'DAGData.lean').read_text()
    weights = json.loads(re.search(r'def tokenWeights : Array Nat := #([^\n]+)', src)[1])
    tails = [prod(weights[t] for t in row) for row in cert['tail_triples']]
    weights_t = [sum(tails[s] for s in t) for t in cert['templates']]
    parents = cert['parents']
    kernel_by = ' := by decide +kernel\n'
    chunk_imports = []
    for start in range(0, len(parents), 512):
        part = start // 512
        name = f'DAGChunks{part}'
        chunk_imports.append('import ' + name)
        lines = ['import DAGChunksBase', 'namespace C7DAG', 'set_option maxRecDepth 30000',
                 'set_option maxHeartbeats 0']
        for i in range(start, min(len(parents), start+512), 64):
            k = i // 64
            subset = parents[i:i+64]
            mass = sum(prod(weights[t] for t in row[:-1]) * weights_t[row[-1]] for row in subset)
            n = sum(len(cert['templates'][row[-1]]) for row in subset)
            lines.append(f'theorem row_chunk{k} : allRows (rowOK 2401) {i} ps{k} = true' + kernel_by)
            lines.append(f'theorem mass_chunk{k} : (ps{k}.map rowVolume).sum = {mass}' + kernel_by)
            lines.append(f'theorem count_chunk{k} : (ps{k}.map numChildren).sum = {n}' + kernel_by)
        (output / (name+'.lean')).write_text('\n'.join(lines+['end C7DAG','']))
    lines = ['import DAGLocal', *chunk_imports, 'namespace C7DAG',
             'set_option maxRecDepth 30000', 'set_option maxHeartbeats 0']
    n_chunks = (len(parents)+63)//64
    cases = [('all_parents_checked', 'allRows (rowOK 2401) 0 parents = true', 'allRows_join', 'row'), ('total_volume', 'mass = claimedMass', 'sum_join', 'mass'),
             ('number_of_rectangles', 'rectCount = 22001', 'sum_join', 'count')]
    for name, statement, join, prefix in cases:
        if prefix == 'row':
            term = f'(show allRows (rowOK 2401) {len(parents)} [] = true from rfl)'
        else:
            f = 'rowVolume' if prefix == 'mass' else 'numChildren'
            term = f'(show (([] : List Nat).map {f}).sum = 0 from rfl)'
        for k in reversed(range(n_chunks)):
            term = f'({join} {prefix}_chunk{k}\n      '+term+')'
        lines.extend([f'theorem {name} : {statement} :=', '  '+term, ''])
    lines.extend(['#print axioms all_parents_checked','#print axioms total_volume',
                  '#print axioms all_token_edges_checked','end C7DAG',''])
    (output / 'DAGFacts.lean').write_text('\n'.join(lines))
if __name__ == '__main__':
    main()
