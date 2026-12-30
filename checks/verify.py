"""Finite exact tests of pin deficits and reconstruction. No asymptotic inference."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json
import sys


def need(ok, what):
    if not ok:
        print("VIOLATION:", what)
        raise SystemExit(10)


def norm(p):
    return p[0]**2 + p[1]**2


def dist2(p, q):
    return norm((p[0]-q[0], p[1]-q[1]))


def area(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])


def cyclic(p, q, r, s):
    return (norm(p)*area(q, r, s) - norm(q)*area(p, r, s)
            + norm(r)*area(p, q, s) - norm(s)*area(p, q, r)) == 0


def bisector(y, z):
    a, b, d = 2*(z[0]-y[0]), 2*(z[1]-y[1]), norm(z)-norm(y)
    g = gcd(a, b, d)
    if (a, b) < (0, 0):
        g = -g
    return a//g, b//g, d//g


def ties(A, x):
    groups = defaultdict(list)
    for y in A:
        if y != x:
            groups[dist2(x, y)].append(y)
    if any(len(g) > 2 for g in groups.values()):
        return None
    pairs = [tuple(g) for g in groups.values() if len(g) == 2]
    need(len(A) == 1 + len(groups) + len(pairs), "fiber identity")
    need(len(pairs) == sum(dist2(x,y) == dist2(x,z)
                           for y,z in combinations(A,2)), "independent triangle count")
    for a,b in [(1,2), (1,3), (2,3), (1,10), (99,100)]:
        need(((b-a)*len(A) < b*len(groups)) == (b*(1+len(pairs)) < a*len(A)),
             "strict threshold")
    return pairs


def check_geometry(A, cap=2):
    if any(not area(*t) for t in combinations(A,3)):
        return None
    if any(cyclic(*t) for t in combinations(A,4)):
        return None
    lines = set()
    counts = Counter()
    for y,z in combinations(A,2):
        a,b,d = line = bisector(y,z)
        need(line not in lines, "shared bisector")
        lines.add(line)
        hits = sum(a*u+b*v == d for u,v in A)
        need(hits <= cap, f"line cap {hits} > {cap} on {A}")
        counts[hits] += 1
    family = [ties(A,x) for x in A]
    if None in family:
        return None
    need(sum(map(len,family)) == counts[1]+2*counts[2], "kite decomposition")
    for (u,v), pairs in zip(A, family):
        for (a,b,d),(e,f,h) in combinations(map(lambda p: bisector(*p),pairs),2):
            det = a*f-b*e
            need(det and u*det == d*f-b*h and v*det == a*h-e*d, "reconstruction")
    return counts[1],counts[2],min(map(len,family))


def coding(m,k,limit=2):
    preimages = Counter()
    bad = 0
    for c in product(range(k),repeat=2*m):
        covered = sum(c[j:j+2] == (0,0) for j in range(0,2*m,2))
        if covered >= 2:
            continue
        bad += 1
        for j in range(0,2*m,2):
            forced = c[:j]+(0,0)+c[j+2:]
            preimages[forced] += 1
    need(max(preimages.values(), default=0) <= limit*k*k, "forced fiber inverse bound")
    need(bad*m <= 2*k**(2*m+2), "bad color bound")
    need(bad == (k*k-1)**m + m*(k*k-1)**(m-1), "binomial identity")


def stress(m,k):
    total = (k*k)**m
    bad = (k*k-1)**m + m*(k*k-1)**(m-1)
    need(m*bad <= 2*k*k*total, "large m estimate")
    if 2*k**3 <= m:
        need(total+k*bad <= 2*total, "sample budget")


def additive(X,Y,Z,k):
    n = len(X)
    K = 16*k*k
    need(len(Y) == len(Z) == n, "equal sizes")
    count = Counter(z-w for z in Z for w in Z)
    P = {d for d,r in count.items() if n <= K*r}
    need(len(P) <= K*n, "popular differences")
    fibers = [{x for x in X if x+y in Z} for y in Y]
    E = sum(map(len,fibers))
    need(n*n <= k*E, "input density")
    choices = 0
    for B in fibers:
        b = len(B)
        bad = {x:sum(x-y not in P for y in B) for x in B}
        if n*n + K*sum(bad.values()) > 2*k*k*b*b:
            continue
        choices += 1
        H = {x for x in B if 4*bad[x] <= b}
        need(n <= 4*k*len(H), "dense subset size")
        D = {x-y for x in H for y in H}
        S = {x+y for x in H for y in H}
        need(all(2*sum(x-t in P and y-t in P for t in B) >= b
                 for x in H for y in H), "common neighbors")
        need(b*len(D) <= 2*len(P)**2, "path bound")
        need(len(D) <= 16*k*k*K*K*len(H), "doubling")
        need(len(S)*len(H) <= len(D)**2, "sum bound")
    need(choices > 0, "selection by averaging")


def triangles(X):
    triples = {(y-x,y,y+x) for x in X for y in X}
    ab = {(a,b) for a,b,c in triples}
    ac = {(a,c) for a,b,c in triples}
    bc = {(b,c) for a,b,c in triples}
    need(len(ab) == len(bc) == len(ac) == len(X)**2, "edge disjointness")
    need(all((a,b,c) in triples for a,c in ac for b in X
             if (a,b) in ab and (b,c) in bc), "unintended triangle")


def check_angles():
    checked = 0
    for size in range(1,7):
        for X in combinations(range(10),size):
            if any(x != y and 2*y-x in X for x in X for y in X):
                continue
            triangles(X)
            checked += 1
            Y = X if 0 in X else range(size)
            additive(X, Y, X, size)
    for n in (17,33,65):
        additive(range(n),range(n),range(n),2)
    return checked


def check_ratios():
    vectors = list(product(range(-5,6),repeat=2))
    directions = defaultdict(set)
    cases = 0
    for (a,b), (c,d) in product(vectors,repeat=2):
        N = a*a + b*b
        if not N or (a,b) == (c,d) or N != c*c + d*d:
            continue
        cases += 1
        L = (a-c)**2 + (b-d)**2
        u,v = a*c+b*d, a*d-b*c
        need(u*u+v*v == N*N and (N-u)**2+v*v > 0, "injectivity")
        need(u*a-v*b == N*c and v*a+u*b == N*d, "rotation")
        need(2*u == 2*N-L, "ratio")
        g = gcd(u,v,N)
        directions[(L//gcd(L,N),N//gcd(L,N))].add((u//g,v//g,N//g))
    need(max(map(len,directions.values())) <= 2, "orientation count")
    return cases


def check_thresholds():
    for k in (1,2,3,7,10,100,1000,10000):
        for t in (2*k**3, 2*k**3+1, 2*(k+1)**3-1):
            need(t+1 <= 16*k**3, "cubic rounding")
            for n in (2*t+1,2*t+2,10*t+3):
                size = 2*n//k
                need((t+1)*size**3 <= 128*n**3, "seed volume")
                for q in (1,2,10,100):
                    h = 2*n*q//(t+1)+1
                    bad = (n*n-1)//(h*((t+1)//2+1))
                    need(q*bad < n, "exception count")
    print("sample scale at k=1, cubic rounding factor 16 * 2^3 = 128.000000")


def layers():
    from math import comb
    for k in (1,2,3,7,10):
        for j in (1,2,3,6,9,13):
            m = 2*k*k*(j+1)
            total = k**(2*m)
            D = [0]
            for i in range(j+2):
                D.append(D[-1]+comb(m,i)*(k*k-1)**(m-i))
            for d in range(1,j+1):
                need(m*D[d+1] <= (d+1)*k*k*D[d+2], "layer count")
                need(2*D[d+1] <= D[d+2], "doubling")
            need(2**j*D[2] <= total, "sparse marking")
    for n in (1,10,100,1000,10000,100000,1000000,10**9):
        j = n.bit_length()
        for d in (1,n//10+1,n//2+1,n):
            if d <= 2*(j+1):
                size = n
            else:
                from math import isqrt
                k = isqrt((d-1)//(2*(j+1)))
                size = 2*n//k
                need(k <= 2**j and 2*k*k*(j+1) < d, "scale")
            need(d*size**2 <= 32*(j+1)*n*n, "quadratic seed bound")


def self_test(control):
    kite = ((0,0),(0,3),(-1,1),(1,1))
    value = check_geometry(kite, 2 if control else 1)
    need(value is not None and value[1] == 1, "control kite")
    coding(2,2)
    print("CONTROL_OK")


def check_shapes(A):
    total = 0
    for x in A:
        ordered = [(y,z) for y in A for z in A if y != z and dist2(x,y) == dist2(x,z)]
        unique = {dist2(x,y) for y in A if x != y}
        need(len(A) <= 1 + len(unique) + len(ordered), "unrestricted deficit")
        ratios = defaultdict(set)
        for y,z in ordered:
            a,b = y[0]-x[0],y[1]-x[1]
            c,d = z[0]-x[0],z[1]-x[1]
            n = dist2(x,y)
            l = dist2(y,z)
            g = gcd(l,n)
            ratios[l//g,n//g].add((y, (a*d-b*c > 0) - (a*d-b*c < 0)))
        need(sum(map(len,ratios.values())) == len(ordered), "distinct oriented witnesses")
        total += len(ordered)
    return total


def test_constructions():
    for m in (2,4,6,8):
        def bend(cubic):
            L = 10**30
            X = [s*2**j for j in range(10,10+m) for s in (-1,1)]
            Y = [s*3**j for j in range(10,10+m) for s in (-1,1)]
            return ([(L*x,x*x+cubic*x**3) for x in X] +
                    [(y*y+cubic*y**3,L*y) for y in Y])
        need(cyclic(*bend(0)[:4]), "quadratic bending obstruction")
        need(check_geometry(bend(1)) == (0,0,0), "asymmetric bending profile")
    for step in (4,5):
        for size in (2,4,8):
            A = []
            x,y = 1,0
            for j in range(step*size):
                scale = 5**(step*size-1-j)
                A.append((x*scale,y*scale))
                x,y = -8*x-4*y,4*x-8*y
            need(dist2(A[0],A[1]) == dist2(A[0],A[2]), "spiral tie")
            need(not area(A[0],A[2],A[3]), "spiral collinearity")
            B = [p for i,p in enumerate(A) if i%step < 3]
            if step == 4:
                need(not area(B[2],B[3],B[4]), "thinned spiral collinearity")
            else:
                need(check_geometry(B) == (size,0,0), "thinned spiral profile")
    print("bending, cubic perturbation, spiral and both thinning tests OK")


def main():
    if "--self-test" in sys.argv:
        self_test("--control" in sys.argv)
        return
    test_constructions()
    layers()
    check_thresholds()
    grid = list(product(range(4),range(4)))
    hist = Counter()
    witnesses = sum(check_shapes(B) for n in range(1,10)
                    for B in combinations(list(product(range(3),repeat=2)),n))
    print("uncapped ordered witnesses", witnesses)
    for size in range(1,7):
        for A in combinations(grid,size):
            result = check_geometry(A)
            if result is not None:
                hist[(size, *result)] += 1
    need(any(l2 and count for (_,_,l2,_),count in hist.items()), "kite coverage")
    control = ((0,0),(0,1),(1,1),(1,2),(2,0))
    need(check_geometry(control) == (1,2,0) and max(len(ties(control,x)) for x in control) >= 2,
         "two-pair pin")
    for k in (1,2,3):
        for m in range(1,6):
            coding(m,k)
    for k in (1,2,3,7,10):
        for m in (1,2,2*k**3-1,2*k**3,2*k**3+1,10000):
            stress(m,k)
    for m in (10,12):
        A = [(s*2**j,0) for j in range(10,10+m) for s in (-1,1)]
        A += [(0,s*3**j) for j in range(10,10+m) for s in (-1,1)]
        need(check_geometry(A) is None and all(len(ties(A,x)) >= m for x in A),
             "two axes control")
    print(json.dumps(sorted(hist.items())))
    print(f"sample fraction for k={k}: 2/{k} = {2/k:.6f}, margin vs 1 = {1-2/k:.6f}")
    constants = {"ratios":str(check_ratios()), "apfree":str(check_angles()), "eligible":str(sum(hist.values())), "types":str(len(hist)),
                 "kites":str(sum(v for (_,_,l,_),v in hist.items() if l))}
    print(json.dumps(constants,sort_keys=True))
    script = Path(__file__).resolve()
    if "--emit" in sys.argv:
        data = {"script":script.name,"script_sha256":sha256(script.read_bytes()).hexdigest(),
                "constants":constants}
        script.with_name("constants.json").write_text(json.dumps(data,indent=2)+"\n")


if __name__ == "__main__":
    main()
