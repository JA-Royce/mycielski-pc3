from detect import need,read
import itertools
def narrow(B):
    # Two compatible 5-chains sharing their middle 3 vertices.
    links=[(i,j) for i in range(7) for j in range(i+1,7) if j<=4 or i>=2]
    for p in itertools.permutations(range(7)):
        if all(set(B[p[i]][1])&set(B[p[j]][0]) for i,j in links):
            C=[[set(),set()] for _ in p]
            for i,j in links:
                u=min(set(B[p[i]][1])&set(B[p[j]][0]));C[i][1].add(u);C[j][0].add(u)
            C[0][0].add(min(B[p[0]][0]));C[6][1].add(min(B[p[6]][1]))
            return [[sorted(l),sorted(r)] for l,r in C]
def thin(raw,c,B):
    vs={i for l,r in B for i in l+r}
    es={tuple(sorted([i,j])) for l,r in B for i in l for j in r}
    C=[tuple(c['bits'][i]) for i in sorted(vs)];M=[]
    for i,j,x,y in c['arcs']:
        if (i,j) in es:
            M.append([i,j,x,y])
            for a,b,d in zip(c['bits'][i],c['bits'][j],(x,y)):
                C.extend([(a,b,-d),(-a,-b,-d)])
            C.append((x,y))
    from detect import canon
    need(not (canon(C)-canon(read(raw)[1])))
    return sorted(vs),M,C
def dimacs(n,C):
    return 'p cnf %s %s\n'%(n,len(C))+''.join(' '.join(map(str,a))+' 0\n' for a in C)
