# Recomputes the numbers of the Computation paragraph from hits_200000.json (written by companions.py).
import json, math
H = json.load(open("hits_200000.json"))
T = [(math.log(R), math.log(c), a, b, c) for a, b, c, R in H]
def least(f):
    lo, hi = 0.0, 8.0
    for _ in range(50):
        e = (lo + hi) / 2
        if f(e): hi = e
        else: lo = e
    return hi
def6 = lambda r, h: least(lambda e: any(t[0] <= 2*r - h + e and t[1] >= r - e for t in T))
thm8 = lambda r, h: least(lambda e: any(t[0] <= 2*r - h + e and t[1] - t[0] >= h - r - e for t in T))
print("triples:", len(T))
for name, f in (("Definition 6", def6), ("Theorem 8, theta = 1", thm8)):
    w = max(T, key=lambda t: f(t[0], t[1]))
    print(name, "least e = %.4f" % f(w[0], w[1]), "extreme triple", w[2:])
r, h = [(t[0], t[1]) for t in T if t[2:] == (1, 239**2, 2*13**4)][0]
print("3+125=128 is a companion of 1+239^2=2*13^4 at e=1 (Theorem 8):",
      any(t[2:] == (3, 125, 128) and t[0] <= 2*r - h + 1 and t[1] - t[0] >= h - r - 1 for t in T))
