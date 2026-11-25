#!/usr/bin/env python3
"""Compute the import closure of a root module inside the port directory.
Usage: port_closure.py ROOTDIR Module.Name  -> prints module names (topological order)"""
import os, re, sys
root, start = sys.argv[1], sys.argv[2]
seen, order = set(), []
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)', re.M)
def path(m): return os.path.join(root, m.replace('.', '/') + '.lean')
def visit(m):
    if m in seen: return
    seen.add(m)
    p = path(m)
    if not os.path.exists(p): return
    for d in imp.findall(open(p, encoding='utf-8').read()):
        if os.path.exists(path(d)): visit(d)
    order.append(m)
visit(start)
print("\n".join(order))
