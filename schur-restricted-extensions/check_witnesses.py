"""Independent finite checks for the explicit colour words and residue tables.
Not the SAT/RUP certificate checker; use Lean for the forcing proofs.
Only Python's standard library is required.
"""
import json
from pathlib import Path

def hits(word, m, blue):
    arity = [3, blue, m]
    n = len(word)
    cs = [None] + list(map(int, word))
    out = []
    for a in range(1, n+1):
        c = cs[a]
        h = arity[c]
        if h*a > n:
            continue
        for b in range(a, n+1):
            if cs[b] != c:
                continue
            for r in range(1, h):
                t = (h-r)*a+r*b
                if t <= n and cs[t] == c:
                    out.append((c,a,b,r,t))
    return out

def check_words():
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    expected = {"word4": {1}, "word4Alt": {2,3}, "one6": {1},
                "twoFour6": {2,4}, "fourFive": {4,5}}
    for row in data:
        word = row["word"]
        m, blue = row["M"], row["blue_arity"]
        assert len(word) == (3*blue+2)*(m+1)-1
        h = hits(word,m,blue)
        assert {(c,r) for c,a,b,r,t in h} == {(2,r) for r in expected[row["name"]]}
        assert [list(x[1:]) for x in h] == row["hits"]
        print(row["name"], len(word), len(h), sorted(expected[row["name"]]))

def check_mod18():
    lo = "110000112222222222"
    hi = "222222221100000011"
    def digit(w, j):
        return int(w[(j-1)%18])
    for i in range(18):
        c = digit(lo,i)
        if c == 2: continue
        for j in range(18):
            for w in (lo,hi):
                if digit(w,j) == c:
                    assert digit(w,2*i+j) != c
    assert digit(lo,3) != digit(hi,9)
    print("modulo 18 short residue table passed")

def check_mod8():
    w = ("01122202","22022212","21202220")
    for p in range(3):
        for q in range(3):
            for k in range(3):
                for i in range(8):
                    for j in range(8):
                        if not (p <= k and q <= k and not (p==2 and q==2)):
                            continue
                        if p==q==0 and k != (0 if 2*i+j+3<=8 else 1):
                            continue
                        if w[p][i] != '2' and w[q][j] == w[p][i]:
                            assert w[k][(2*i+j+2)%8] != w[p][i]
    for p in (0,1):
        assert all(w[p][(r-1)%8]!='2' for r in (3,7))
    assert {r for r in (0,2,4,6) if w[2][(r-1)%8]=='2'} == {6}
    print("modulo 8 short residue and green tables passed")

def check_tail():
    prefix = "00111111011111002222200222220"
    suffix = "10011111101121100"
    assert len(prefix)==29 and len(suffix)==17
    def low(i): return int(prefix[i-1]) if 1<=i<=29 else 2
    def high(i): return int(suffix[i]) if 0<=i<=16 else 2
    for a in range(1,30):
        c = low(a)
        if c==2: continue
        h = (3,5)[c]
        for b in range(a,30):
            if low(b)==c:
                for r in range(1,h):
                    assert low((h-r)*a+r*b) != c
        for off in range(17):
            if high(off)==c:
                assert high((h-1)*a+off)!=c
    assert min(i for i in range(1,30) if low(i)==2) == 17
    assert [i for i in range(17) if high(i)==2]==[12]
    assert {(r,17+12//r) for r in range(1,13) if 12%r==0
            and low(17+12//r)==2}=={(3,21),(4,20),(6,19),(12,18)}
    print("short tail tables and factor pairs passed")

if __name__=="__main__":
    check_words()
    check_mod18()
    check_mod8()
    check_tail()
    print("PASS (finite witnesses and arithmetic tables only)")
