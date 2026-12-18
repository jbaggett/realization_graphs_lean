"""Order-eleven matroid census, reproducible from this file (2026-12-12).  Cited by Section 11.2.

Claim: eleven is the smallest ground order at which some graphical degree sequence has NO ground
vertex whose family I_v of realizable neighborhoods is a matroid basis family, and at order eleven
exactly six sequences (non-increasing representatives) have none.

Method, written independently of the rest of compute/.  I_v is shifted in the degree order on
V - {v} (Theorem 5.3), and a shifted family is a matroid basis family exactly when it has a
Gale-greatest member (Klivans).  The coordinatewise maximum M of the sorted members is a k-set, and
I_v has a greatest member if and only if M is itself a member.  So one pivot costs an enumeration of
I_v and one further Erdos-Gallai test.

I_v is invariant under permuting vertices of equal degree, so a neighborhood is enumerated once per
vector of counts (how many neighbors in each degree class), represented by the LAST vertices of each
class, which is the Gale-largest set with those counts; that loses no coordinatewise maximum.  One
pivot per degree class is tested, equal-degree pivots having isomorphic families.

What the generator emits: every non-increasing tuple of length n with entries in 0..n-1 that passes
Erdos-Gallai, for n = 1..NMAX.  Nothing is skipped or capped.  Usage: python3 <this file> [NMAX=11].
Runtime: a few seconds at NMAX = 11 on 30 workers.
"""
import itertools, sys
from multiprocessing import Pool

def graphical(z):
    z = sorted(z, reverse=True)
    if z and z[-1] < 0: return False
    if sum(z) % 2: return False
    n = len(z)
    for t in range(1, n + 1):
        if sum(z[:t]) > t * (t - 1) + sum(min(x, t) for x in z[t:]): return False
    return True

def has_matroid_vertex(d):
    """d non-increasing.  True if some vertex v has a Gale-greatest realizable neighborhood."""
    n = len(d)
    for v in range(n):
        if v and d[v] == d[v - 1]: continue            # one pivot per degree class
        k = d[v]
        others = [u for u in range(n) if u != v]        # already in non-increasing degree order
        classes = []                                    # positions (1-based in `others`) by degree
        for pos, u in enumerate(others, 1):
            if classes and d[others[classes[-1][-1] - 1]] == d[u]: classes[-1].append(pos)
            else: classes.append([pos])
        top = None; members = 0
        for counts in itertools.product(*[range(len(c) + 1) for c in classes]):
            if sum(counts) != k: continue
            S = [p for c, m in zip(classes, counts) for p in c[len(c) - m:]]   # last m of each class
            Sset = set(S)
            if not graphical([d[others[p - 1]] - (p in Sset) for p in range(1, n)]): continue
            members += 1
            top = S if top is None else [max(a, b) for a, b in zip(top, S)]
        assert members >= 1, (d, v)                      # d graphical, so I_v is nonempty
        Tset = set(top); assert len(Tset) == k
        if graphical([d[others[p - 1]] - (p in Tset) for p in range(1, n)]): return True
    return False

def work(d):
    try:
        return d, has_matroid_vertex(d)
    except StopIteration:                               # never let one end the pool's iterator
        raise RuntimeError(d)

if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    with Pool(30) as pool:
        for n in range(1, NMAX + 1):
            seqs = [d for d in itertools.combinations_with_replacement(range(n - 1, -1, -1), n) if graphical(d)]
            out = pool.map(work, seqs, chunksize=64)
            assert len(out) == len(seqs)
            none = sorted((d for d, ok in out if not ok), reverse=True)
            print(f"n={n:2d}  graphical sequences {len(seqs):6d}  with no matroid vertex {len(none)}")
            for d in none: print("     ", d)
