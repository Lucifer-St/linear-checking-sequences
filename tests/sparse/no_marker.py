"""Exhibit the failure of omitting the 110 immediately after each code."""
from hashlib import sha256
from run import emit, Table, simulate
from decode import P, require

def trial():
    m,d=9,40
    base,word,_,size,_=emit(m,d,119)
    k=size["k"]
    ring=base.outputs[0]
    starts=[x for x in range(k) if all(ring[(x-1+i)%k]==b'0110'[i] for i in range(4))]
    assert len(starts)==m*m
    a=next(x for x in starts if x+d in starts and (x+2*d)%k not in starts)
    q=a+d-1
    # Block at a+d is marked, so it has a long empty interval.
    assert base.targets[1][q]==q and base.targets[1][a+d+P]==base.targets[1][a+d+P+1]
    jumps=base.targets[1].copy()
    jumps[q]=q+1
    def pair(bits):
        o=(bits,base.outputs[1])
        x,xe=simulate(Table(base.root,base.targets,o),word)
        y,ye=simulate(Table(base.root,(base.targets[0],jumps),o),word)
        assert xe==ye
        return x==y,sha256(x).hexdigest(),sha256(y).hexdigest()
    off=bytearray(ring)
    for x in starts:
        assert off[x:x+3]==b'110'
        off[x:x+3]=b'000'
    a0=pair(bytes(off))
    a1=pair(ring)
    assert a0[0] and not a1[0]
    print("k",k,"d",d,"source",q,"length",len(word))
    print("same response without boundary marker",*a0)
    print("same response with boundary marker",*a1)

if __name__=="__main__":
    trial()
