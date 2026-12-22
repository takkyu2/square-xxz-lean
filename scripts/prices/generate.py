"""Generate the unchecked natural-number price tables for the 6 by 5 witness."""
from expand import expand
from pathlib import Path
from sys import argv


def compress(mapping):
    # A two-level displacement table. Injectivity is irrelevant to the proof.
    n=len(mapping)
    a=(n//4).bit_length()
    s=2**a
    size=((n*11//10+127)//128)*128
    for mult in range(1274126177,1274176177,2):
        rows=[[] for _ in range(s)]
        used=set()
        for k,f in mapping.items():
            v=k*mult
            u=(v>>28)%s
            w=(v>>9)%size
            if (u,w) in used:
                break
            used.add((u,w))
            rows[u].append((w,f))
        else:
            table=[None]*size
            disp=[0]*s
            for i in sorted(range(s),key=lambda i:-len(rows[i])):
                row=rows[i]
                d=0
                while d<size and any(table[(w+d)%size]!=None for w,f in row):
                    d+=1
                if d==size:
                    break
                disp[i]=d
                for w,f in row:
                    table[(w+d)%size]=f
            else:
                return a, mult, disp, [z or 0 for z in table]
    raise ValueError("Too many collisions")


def literal(values,width):
    assert min(values)>=0 and max(values)<1<<width
    return '0x'+''.join(f'{x:0{width//4}x}' for x in reversed(values)).lstrip('0') if any(values) else '0'


def emit(mapping,name,chunk=256):
    a, mult, disp, values=compress(mapping)
    out=[]
    def reader(n,vals,bits):
        # Balanced dispatch, with sharing every two levels.
        chunks=[literal(vals[i:i+chunk],bits) for i in range(0,len(vals),chunk)]
        def f(lo,hi,j=0):
            if hi==lo+1:
                return chunks[lo]
            mid=(hi+lo)//2
            left=f(lo,mid,j+1)
            right=f(mid,hi,j+1)
            cond=f'(bif Nat.ble k {mid*chunk-1} then {left} else {right})'
            if j%2:
                return cond
            nm=n+'_'+str(lo)+'_'+str(hi)
            out.append(f'def {nm} (k : Nat) : Nat := {cond}\n')
            return f'({nm} k)'
        e=f(0,len(chunks))
        out.append(f'def {n} (k : Nat) : Nat := Nat.land {2**bits-1} (Nat.shiftRight {e} (Nat.mul {bits} (Nat.land k {chunk-1})))\n')
    reader(name+'D',disp,20)
    reader(name+'T',values,48)
    out.append(f'''def {name} (code : Nat) : Nat :=
  let v := Nat.mul code {mult}
  {name}T (Nat.mod (Nat.add (Nat.shiftRight v 9) ({name}D (Nat.land (Nat.shiftRight v 28) {2**a-1}))) {len(values)})
''')
    print(name,'size',len(values),len(disp),len(out))
    return '\n'.join(out)


def mask(vs): return sum(1<<i for i in vs)


def generate(a):
    assert a['w']==6 and a['h']==5 and a['clip']==1 and a['deg']==3 and a['diagonal']==0
    edges=a['edges']
    P=a['P']
    active=a['active']
    flows=a['flows']
    print('mask P',mask(P),'A',mask(a['A']))
    print('masks')
    for d in (1,6):
        for s in (edges,active):
            print('pair',d,len(s),mask(j for i,j in s if i-j==d),mask(i for i,j in s if i-j==d))
        print('flow',d,flows[d][0])
        for v in (1,6):
            print('Q active',v,mask(j for i,j in active if i-j==v and (1<<i|1<<j) in flows[d][1]))
    out=['set_option maxRecDepth 4096\n']
    for d in (1,6):
        f,g=flows[d][2:]
        out.append(emit({k:v+2**44 for k,v in f.items()},'f'+str(d)))
        out.append(emit({k:v+2**44 for k,v in g.items()},'g'+str(d)))
    out.append(emit(a['prices'],'move'))
    for q in range(3):
        weights=[sum(i==v or j==v for i,j in edges) for v in range(q*10,q*10+10)]
        totals=[sum(d for i,d in enumerate(weights) if x>>i&1) for x in range(1024)]
        lit=literal(totals,8)
        out.append(f'def box{q} (x : Nat) : Nat := Nat.land 255 (Nat.shiftRight {lit} (Nat.mul 8 (Nat.land x 1023)))\n')
    return '\n'.join(out)


if __name__=='__main__':
    d=expand(argv[1])
    data=generate(d)
    Path('Prices.lean').write_text('module\n\n@[expose] public section\nnoncomputable section\nnamespace XY.Square.Price\n\n'+data+'\nend XY.Square.Price\n')
    from collections import Counter
    print('test',Counter(x>>18 for x in d['configs']).most_common(5))
