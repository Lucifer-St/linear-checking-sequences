"""Test all partial pairings inside a single 17-state specification."""
from math import factorial

def pairings(items):
    if not items:
        yield ()
        return
    i, *xs = items
    yield from pairings(xs)
    for j in xs:
        for rest in pairings([x for x in xs if x!=j]):
            yield ((i,j),)+rest

def run(table,word):
    q=0
    path=[]
    answer=[]
    for c in word:
        path.append(q)
        q,bit=table[q,int(c)]
        answer.append(bit)
    assert q==0
    return path,answer

def test(n):
    # Each visit is a0, a1, b0, a1, b1. Switch a0 and b1.
    # The visit has even parity. The loop a0 precludes a gradient.
    ref={(0,0):(1,1),(0,1):(0,0)}
    for i in range(n):
        a=1+2*i
        b=a+1
        ref[a,0]=(a,0)
        ref[a,1]=(b,1)
        ref[b,0]=(a,1)
        ref[b,1]=(a+2 if i<n-1 else 0,0)
    word='0'+'01011'*n
    x,answer=run(ref,word)
    signatures=set()
    for pairs in pairings(list(range(n))):
        new=ref.copy()
        for i,j in pairs:
            for h,key in [(1,0),(2,1)]:
                u,v=(2*i+h,key),(2*j+h,key)
                new[u],new[v]=new[v],new[u]
        y,out=run(new,word)
        assert answer==out
        seen={}
        signature=tuple(seen.setdefault(q,len(seen)) for q in y)
        assert signature not in signatures
        signatures.add(signature)
        groups=[set(signature[1+5*i:6+5*i]) for i in range(n)]
        joins={(i,j) for i in range(n) for j in range(i+1,n) if groups[i]&groups[j]}
        assert joins==set(pairs)
    expected=sum(factorial(n)//(factorial(n-2*r)*2**r*factorial(r)) for r in range(n//2+1))
    assert len(signatures)==expected
    print('blocks',n,'states',len(ref)//2,'letters',len(word),'distinct source partitions',expected)
if __name__=='__main__':
    test(8)
