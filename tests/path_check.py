"""Independent path smoke test with exhaustive trace-compatible table search."""
from math import ceil,log2


def case(k):
    v=(0,1)
    p=ceil(6*log2(k))
    word=v*(k+p)+((0,)+v*p+(0,)+v*(p+1))*k
    q=0
    seen={}
    expected={}
    response=[]
    for b in word:
        if q not in seen:
            seen[q]=len(seen)
        y=q+(1 if q%2==b else -1)
        if not 0<=y<k:
            y=q
        bit=int(q==0) if b==0 else (q%2)
        response.append(bit)
        if y not in seen:
            seen[y]=len(seen)
        expected[seen[q],b]=(bit,seen[y])
        q=y
    assert len(expected)==2*k
    used={}
    nodes=0
    accepted=0

    def search(i,x,active):
        # Names in order of first occurrence. States absent from the entire
        # path would be allowed by any leaf with active < k.
        nonlocal nodes,accepted
        nodes+=1
        while i<len(word):
            cell=(x,word[i])
            if cell not in used:
                for y in range(min(active+1,k)):
                    used[cell]=(response[i],y)
                    search(i+1,y,max(active,y+1))
                del used[cell]
                return
            bit,x=used[cell]
            if bit!=response[i]:
                return
            i+=1
        # No check on x. The final transition can even introduce a new state.
        assert active==k and len(used)==2*k and used==expected
        accepted+=1

    search(0,0,1)
    assert accepted==1
    print('path k',k,'letters',len(word),'search nodes',nodes,'complete tables',accepted)

if __name__=='__main__':
    for k in range(2,7):
        case(k)
