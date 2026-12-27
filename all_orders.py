"""Audit the every-order extension of the labelled template count.

Python 3.9+, standard library. Run python -B all_orders.py. No Lean invocation.
Use m = 14 + 8n + d and q = 11 + 9n + d throughout.
The first check combines all grouped terms for d up to two and compares to a
separate direct support count. The second generates individual retained
templates with larger deficits, including short rows, displaced double bases
and negative formal matching sizes, and tests exact rational evaluations.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import factorial, prod


@lru_cache(maxsize=None)
def factorial_ratio(n, offset):
    if offset >= 0:
        return 1, prod(range(n+1,n+offset+1))
    return prod(range(n+offset+1,n+1)), 1


def rational_at(offsets, n):
    # For every term, make the same choice of orientation at every order.
    A,B,U,W,G,H,J = offsets
    assert A+B>=-2 and G+H>=6
    if H < 0:
        A,B,U,W,G,H = B,A,W,U,H,G
    assert H>=0 and G>=W and J>=U
    za,da = factorial_ratio(n,A)
    zb,db = factorial_ratio(n,B)
    k = 3*n
    num = (za*zb*prod(range(k+W+1,k+G+1))*prod(range(k+U+1,k+J+1))*
           prod(range(k+1,k+H+1)))
    return num, da*db


def direct_at(offsets, n):
    # The finite-order combinatorial formula, with infeasibility explicit.
    A,B,U,W,G,H,J = offsets
    a,b,u,w = A+n,B+n,U+3*n,W+3*n
    if min(a,b,u,w) < 0:
        return 0, 1
    num = factorial(n)**2*prod(factorial(3*n+i) for i in (G,H,J))
    den = factorial(3*n)*prod(map(factorial,(a,b,u,w)))
    return num,den


def small_orders():
    from count_records import templates
    from count_small import aggregate
    for d in range(3):
        terms,_ = templates(d)
        for n in range(8):
            total = Counter()
            for row,weight in terms.items():
                num,den = rational_at(row[3:],n)
                if num:
                    total[row[:3]] += weight*Fraction(num,den)
            assert dict(total)==dict(aggregate(n,d))
        print("d",d,"grouped terms",len(terms),"all 8 orders agree by R,J,K")


# A row consists of its base and support. Fixed pairs are recorded separately.
# Each row entry is a string of distinct columns, in increasing order.
A,B,C = set("12"),set("34"),set("5")
H,X,Y = "1234","125","345"
whole = (H,X,Y)


def own_rows(rows, pairs, d):
    """Return the additive parameters b,d,K,h_A,h_B,x_A,x_C,y_B,y_C."""
    matched = set()
    for r,i,t,j in pairs:
        S,T = rows[r][1],rows[t][1]
        assert r!=t and i in S and j in T
        assert i not in rows[r][0] and j not in rows[t][0]
        assert (r,i) not in matched and (t,j) not in matched
        matched.update([(r,i),(t,j)])
        if i==j:
            assert set(S)&set(T)=={i}
        else:
            assert i not in T or j not in S
            for k in (set(S)&set(T))-{i,j}:
                assert all(not {i,j,k} <= set(V) for V in whole)
        assert S not in whole or T not in whole or "5" in (i,j) and {S,T}=={X,Y}
    counts = [0]*6
    for r,(base,S) in enumerate(rows):
        assert set(base)<=set(S) and any(set(S)<=set(V) for V in whole)
        assert (len(base)==2 or S not in whole or base=="5" or
                any(r==u for u,i in matched))
        for i in set(S)-set(base):
            if (r,i) in matched:
                continue
            assert S in whole
            counts[2*whole.index(S) + int(i in (B if S==H else C))] += 1
    return (len(rows),d,len(pairs),*counts)


def bases(limit):
    """Start with ten double bases. Sometimes move or truncate a row."""
    special = ["".join(t) for t in combinations("12345",2)]
    for p,q,ac,bc,ab,n in product(range(2),range(2),range(2),range(2),(0,2,6),range(2)):
        d = p+q+4*ac+4*bc+ab+9*n
        if d>limit:
            continue
        rows = [(base, H if "5" not in base else X if base[0] in A else Y)
                for base in special]
        pairs=[]
        for flag,base,S in [(p,"12",X),(q,"34",Y),(ac,"15","15"),(bc,"35","35")]:
            if flag:
                rows[special.index(base)]=(base,S)
        if ab:
            r=special.index("13")
            rows[r]=("13","13" if ab==6 else "123")
            if ab==2:
                pairs.append((r,"2",len(rows),"3"))
                rows.append(("4",Y))
        if n:
            rows.append(("1","1"))
        yield own_rows(rows,pairs,d)


# One literal realization for every orientation of each leading group.
blocks = [
    own_rows([("3","123"),("4",Y),("4",Y)],[(0,"1",1,"3"),(0,"2",2,"3")],1),
    own_rows([("1","134"),("2",X),("2",X)],[(0,"3",1,"1"),(0,"4",2,"1")],1),
    own_rows([("5",X)],[],1), own_rows([("5",Y)],[],1),
    own_rows([("1",X),("3",Y)],[(0,"5",1,"4")],1),
    own_rows([("1",X),("3",Y)],[(0,"2",1,"5")],1),
]


def sequences(limit, base, idx=0):
    if idx==len(blocks):
        yield base
        return
    for i in range(limit-base[1]+1):
        yield from sequences(limit,tuple(x+i*y for x,y in zip(base,blocks[idx])),idx+1)


def balance(entry):
    b,d,k,ha,hb,xa,xc,yb,yc = entry
    # Solve the four simultaneous balance equations at n=0.
    c0 = ha-yc
    c1 = hb-xc
    total,rem = divmod(14+d-b-c0-c1,4)
    a,odd = divmod(total+c0-c1+yb-xa,2)
    assert rem==odd==0 and total>=-2
    z=total-a
    g1,g2 = ha+a+2*z,hb+2*a+z
    u,w=g2-xc,g1-yc
    g3=u+xa
    assert g3==w+yb and g1+g2+g3+k==11+d
    assert b+a+z+u+w==14+d
    return a,z,u,w,g1,g2,g3


def large_orders(limit=12):
    totals = Counter()
    bad = Counter()
    for base in bases(limit):
        for entry in sequences(limit,base):
            d=entry[1]
            totals[d]+=1
            coeff=balance(entry)
            a,b,u,w,g,h,j=coeff
            assert min(a,b)>=-d-1 and min(u,w)>=3-3*d
            if h<0:
                bad["swap"]+=1
            start = max(0,-a,-b,-(u//3),-(w//3))
            assert start<=d+1
            orders={0,1,2,d,d+1,d+2,start}
            if start>0:
                orders.add(start-1)
            if d>0:
                orders.add(d-1)
            for n in orders:
                num,den = rational_at(coeff,n)
                left,right = direct_at(coeff,n)
                assert den>0 and num*right==den*left
                assert (num!=0)==(n>=start)
                if j+3*n<0:
                    bad["negative g3"]+=1
                if min(a,b)+n<0:
                    bad["negative H count"]+=1
                elif w+3*n<0:
                    bad["negative w"]+=1
                elif u+3*n<0:
                    bad["negative u only"]+=1
                bad["evaluations"]+=1
    assert all(bad[k]>0 for k in ("negative g3","negative H count","negative w",
                                   "negative u only","swap"))
    print("template family sizes by d",dict(sorted(totals.items())))
    print("templates",sum(totals.values()),"checks",dict(bad))
    for d in range(limit+1):
        entry = tuple(x+d*y for x,y in zip(next(bases(d)),blocks[2]))
        coeff=balance(entry)
        assert rational_at(coeff,d)[0]==0 and rational_at(coeff,d+1)[0]>0
    print("last missing template verified for 0 <= d <=",limit)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    small_orders()
    large_orders()
