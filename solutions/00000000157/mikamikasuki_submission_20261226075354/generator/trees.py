"""Generator of candidate deletion certificates for the 12-site block.
The generated parent/rank data must be checked against the Lean adjacency.
"""
from collections import deque
from itertools import combinations
import json

edges = [(0,1),(1,2),(2,0),(0,3),(1,5),(2,7),
         (9,10),(10,11),(11,9),(9,4),(10,6),(11,8),
         (3,4),(4,5),(5,6),(6,7),(7,8),(8,3)]
vertices = range(12)
neighbors = [sorted(b for a,b in edges + [(y,x) for x,y in edges] if a == v)
             for v in vertices]

def certificate(deleted):
    root = min(set(vertices).difference(deleted))
    todo = deque([root])
    rank, parent = [None]*12, list(vertices)
    rank[root] = 0
    while todo:
        u = todo.popleft()
        for v in neighbors[u]:
            if v in deleted or rank[v] is not None:
                continue
            rank[v] = rank[u]+1
            parent[v] = u
            todo.append(v)
    for v in vertices:
        if v not in deleted and v != root:
            p = parent[v]
            assert p in neighbors[v] and p not in deleted and rank[p] < rank[v]
    return dict(deleted=deleted,root=root,parent=parent,rank=[r or 0 for r in rank])

if __name__ == '__main__':
    for size in range(3):
        for deleted in combinations(vertices,size):
            print(json.dumps(certificate(deleted)))
