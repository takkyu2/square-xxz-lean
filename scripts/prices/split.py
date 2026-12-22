"""Partition the binary decision tree into independent kernel checks."""
from pathlib import Path

def generate(folder):
    folder=Path(folder)
    folder.mkdir(exist_ok=True)
    names=[f'Rows{i}' for i in range(12)]
    head='module\n\npublic import XXZ.Count\n\n'
    body='@[expose] public section\nnamespace XY.Square.Price\n\nset_option maxHeartbeats 1000000000\nset_option maxRecDepth 4096\n\n'
    end='end XY.Square.Price\n'
    files=[[] for _ in names]
    def prove(n,x):
        if n==18:
            name='rows'+str(x)
            i=sum(len(g) for g in files)%len(files)
            files[i].append(f'theorem {name} : tree {n} {x} = true := by decide +kernel\n\n')
            return name
        n-=1
        flag=1<<n
        left=prove(n,x)
        if (520093662 & flag) and not (flag & (((x>>1)&243136462)|((x>>6)&8126430))):
            right=prove(n,x+flag)
            return f'(joinBoth {n} {x} {left}\n    {right})'
        return f'(joinOne {n} {x} {left} rfl)'
    value=prove(30,0)
    for name,lines in zip(names,files):
        (folder/(name+'.lean')).write_text(head+body+''.join(lines)+end)
    deps=''.join('public import XXZ.Checks.'+n+'\n' for n in names)
    (folder.parent/'Exhaust.lean').write_text('module\n\n'+deps+'\n'+body+
        'theorem checked : tree 30 0 = true :=\n  '+value+'\n\n'+end)

if __name__=='__main__':
    generate('XXZ/Checks')
