#!/usr/bin/env python3
"""Bound peak compiler memory by dividing one verified file into reusable modules."""
import argparse
from pathlib import Path
import re
def main():
    p=argparse.ArgumentParser()
    p.add_argument("folder",type=Path)
    args=p.parse_args()
    d=args.folder
    f=d/"Side9.lean"
    t=f.read_text()
    header=t[:t.index("def hit0")]
    footer="end F9\nend C7Sides\n"
    tasks=[]
    def write(n, imports, body):
        pre=header.replace("import SideCore", "\n".join("import "+i for i in imports))
        (d/(n+".lean")).write_text(pre+body+footer)
        tasks.append(n)
    cols=[]
    for i in range(9):
        chunk=t[t.index(f"def hit{i}"):t.index(f"def hit{i+1}" if i<8 else "def cols")]
        n=f"Side9Col{i}"
        write(n,["SideCore"],chunk)
        cols.append(n)
    write("Side9Columns",cols,t[t.index("def cols"):t.index("def b0")])
    subs=[]
    N=len(re.findall(r"def b[0-9]+ : Book",t))
    for i in range(0,N,6):
        a=t.index(f"def b{i} : Book")
        b=t.index(f"def b{i+6} : Book") if i+6<N else t.index("def g0_0")
        n=f"Side9Leaf{i//6:02d}"
        write(n,["Side9Columns"],t[a:b])
        subs.append(n)
    write("Side9",subs,t[t.index("def g0_0"):-len(footer)])
    (d/"side9_build_order.txt").write_text("\n".join(tasks)+"\n")
if __name__=="__main__":
    main()

