"""Expand a candidate cone witness into window prices. No code is trusted in Lean."""
from pathlib import Path
from collections import Counter
from itertools import product
import numpy as np
from sys import argv


def columns(counts, coefs, anchors=()):
    pivot = None
    seen = set()
    out = Counter()
    for key, counter in counts.items():
        c = +Counter()
        c.update(counter)
        if anchors and c[anchors[0]]:
            if pivot is None:
                pkey, pivot = key, c
                continue
            a, b = pivot[anchors[0]], counter[anchors[0]]
            for i in counter:
                c[i] *= a
            for i in pivot:
                c[i] -= b*pivot[i]
            assert all(c[j]==0 for j in anchors)
        else:
            a, b = 1, 0
        col = tuple(sorted((i,n) for i,n in c.items() if n))
        if not col:
            continue
        sign = 1 if col[0][1]>0 else -1
        col = tuple((i,n*sign) for i,n in col)
        if col not in seen:
            seen.add(col)
            v = sign*next(coefs)
            out[key] += a*v
            if b:
                out[pkey] -= b*v
    return out


def expand(path):
    with np.load(path, allow_pickle=False) as f:
        w,h,clip,deg,diagonal,hopping = map(int,f['key'])
        scale = int(f['scale'].item())
        phi, hop, diag = (iter(list(map(int,f[k]))) for k in ('phi','hop','diag'))
    assert hopping
    P = [x+w*y for y in range(h) for x in range(w)
         if min(x,w-1-x)+min(y,h-1-y)>=clip]
    def nb(i):
        return sum(1<<j for j in P if abs(i%w-j%w)+abs(i//w-j//w)==1)
    edges = [(i,j) for i in P for j in P if j<i and nb(i)>>j&1]
    A = [i for i in P if nb(i).bit_count() >= deg]
    active = [(i,j) for i,j in edges if i in A and j in A]
    masks = {(1<<i)|(1<<j) for i,j in active}
    configs = [0]
    for i in P:
        n = nb(i)
        configs += [x | (1<<i) for x in configs if not x&n]
    maps = []
    classes = {}
    ids = {}
    for a,b,c in product(range(2), repeat=3):
        if c and w != h:
            continue
        def image(i):
            x,y = i%w,i//w
            if a: x=w-1-x
            if b: y=h-1-y
            return y+w*x if c else x+w*y
        if not all(image(i) in P for i in P):
            continue
        m = {0:0}
        for x in configs[1:]:
            i=x.bit_length()-1
            m[x]=m[x^(1<<i)] | (1<<image(i))
        for i,j in active:
            m[1<<i|1<<j]=m[1<<i]|m[1<<j]
        maps.append(m)
    for x in configs:
        key=min(m[x] for m in maps)
        ids[x]=classes.setdefault(key,len(classes))
    empty = {x:sum((x & ((1<<i)|(1<<j)))==0 for i,j in edges) for x in configs}
    anchors = tuple(ids[x] for x in classes if not empty[x])
    df, hf, tr = [], [], []
    vec=[1,w]+([w+1] if diagonal else [])
    for v in vec:
        xmask = sum(1<<i for i in P if i+v in P and (v==w or i%w<w-1))
        col = {}
        for x,r in ids.items():
            a,b=x&xmask,(x>>v)&xmask
            if a!=b:
                col.setdefault(a,Counter())[r] += 1
                col.setdefault(b,Counter())[r] -= 1
        df.append(columns(col,phi,anchors))
        tr.append((v,xmask,{b for b in masks if b&xmask==b and b<<v in masks}))
    arcs = {}
    mult = Counter()
    hc = [{} for _ in tr]
    moves = []
    for i,j in active:
        bits = (1<<i)|(1<<j)
        no = nb(i)|nb(j)
        for x in configs:
            if x & no:
                continue
            a,b=x|1<<i,x|1<<j
            key=min((m[bits],m[x]) for m in maps)
            if key not in arcs:
                arcs[key]=len(arcs)
            t=arcs[key]
            mult[t]+=1
            moves.append((a,b,t,x|bits,bits))
            for col,(v,mask,allow) in zip(hc,tr):
                rb=(bits>>v)&mask
                if rb in allow:
                    col.setdefault(rb|((x>>v)&mask),Counter())[t]-=1
                if bits in allow:
                    col.setdefault(bits|(x&mask),Counter())[t]+=1
    mix = [columns(col,hop) for col in hc]
    # Average by summing over all window isometries. A reversed translation changes sign.
    flows = {}
    for v, mask, allow in tr:
        flows[v]=(mask,allow,Counter(),Counter())
        if v==w+1:
            flows[w-1]=(mask<<1,{b<<1 for b in allow},Counter(),Counter())
    for (v,mask,allow),dc,mc in zip(tr,df,mix):
        i = (mask&-mask).bit_length()-1
        for m in maps:
            d=m[1<<(i+v)].bit_length()-m[1<<i].bit_length()
            def conjkey(k):
                s=0
                while k:
                    s |= m[k&-k]
                    k &= k-1
                return s if d>0 else s>>-d
            u,valid,f,g=flows[abs(d)]
            assert conjkey(mask)==u
            assert {conjkey(b) for b in allow}==valid
            for c,r in [(dc,f),(mc,g)]:
                for k,n in c.items():
                    r[conjkey(k)]+=n if d>0 else -n
    scale *= len(maps)
    assert scale%len(active)==0
    base=2*scale//len(active)
    debit=Counter()
    for x in configs:
        for v,(mask,_,f,_) in flows.items():
            debit[x]+=f.setdefault((x>>v)&mask,0)-f.setdefault(x&mask,0)
    prices={}
    diag=list(diag)
    assert len(arcs)==len(diag) and not list(phi) and not list(hop)
    for a,b,t,y,bits in moves:
        q=base
        for v,(mask,allow,_,g) in flows.items():
            if bits in allow:
                q+=g.setdefault(y&mask,0)
            if (bits>>v)&mask in allow:
                q-=g.setdefault((y>>v)&mask,0)
        weight=len(maps)//mult[t]
        assert q%weight==0
        p=diag[t]
        c=max(1,abs(p))
        r=-((-(q//weight)**2)//c)
        if (p<0) != (ids[a]>ids[b]):
            c,r=r,c
        if ids[a]==ids[b]:
            c=r=(c+r)*weight//2
        else:
            c*=weight
            r*=weight
        assert c*r>=q*q and y not in prices
        if r==0: r=1
        prices[y]=r-1
        debit[b]+=r
        debit[a]+=-((-q*q)//r)
    from fractions import Fraction
    assert all(debit[x]<=0 for x in configs if not empty[x])
    rate=max(Fraction(2*len(edges)*debit[x],empty[x]*scale) for x in configs if empty[x])
    print('scale',scale,'base',base,'rate',rate,float(rate),'moves',len(prices),'size',len(configs))
    print('points',P,'active',A,'edges',len(edges),len(active))
    for d,(mask,bs,f,g) in flows.items():
        print(d,mask,len(bs),len(f),max(map(abs,f.values())),len(g),max(map(abs,g.values())))
    print('max price',max(prices.values()))
    return locals()


if __name__=='__main__':
    expand(argv[1])
