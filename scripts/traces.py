#!/usr/bin/env python3
"""Reassemble the singlet moment functional with its actual checked prices."""
import hashlib
import re
from collections import Counter
from fractions import Fraction

import dots
import measures
from dotcore import convert
from orbit_spin import Model, orbit, radii
from spatial_dual import header, _dict
from tiles import INPUTS, MEAN


def prices():
    p=dots.DEC/"inputs"/"singlet.npz"
    assert hashlib.sha256(p.read_bytes()).hexdigest()==INPUTS["singlet"]
    h=header(p)
    text=(dots.ROOT/"XXZ"/"Tiled"/"SingletBounds.lean").read_text()
    result=text.split("def result : Note :=")[1].splitlines()[0]
    z,fee=(int(a,0) for a in re.findall(r"-?0x[0-9a-f]+",result))

    def at(k,i,j):
        return ((z >> (480*(k+4*i+24*j)))+(1<<479))%(1<<480)-(1<<479)

    den=25*MEAN*(1<<48)
    v=_dict(h["even"])
    for k in [1,2,3]:
        d=2*k-1
        for r in radii(d,False):
            i,j,_=r
            v[d,r]=(-(at(k,i,j)+at(k,j,i))//den)*len(orbit(r))
    return h,v,(Fraction(fee,den)+30000000)/(1<<64)+Fraction(1,50000)


def functional():
    W,rows,idx=measures.all_rows()
    h,v,fee=prices()
    print("fee",float(fee),flush=True)
    result=Counter()
    cost=0
    model=Model(1,None,True)
    model.half=1
    for n,i,j,*_,data,c in rows:
        r=(i,j,0)
        x=v.get((n,r),0)*(1<<(5-n))
        if not x:
            continue
        sign=(-1)**(i+j)
        # Compare all three contracted components with the old projected x component.
        old=convert(model.moment(n,r))
        now={k:Fraction(sign*w*3**len(k),3) for k,w in data.items() if w}
        assert now==old,(n,i,j)
        cost+=abs(x)*c
        for k,w in data.items():
            result[k]+=sign*x*w
    assert cost*4 < 1<<128
    print("keys",len(idx),"nonzero",sum(1 for k,x in result.items() if x),"cost",cost,flush=True)
    return W,idx,result,cost


def write():
    W,idx,data,cost=functional()
    z=sum(v<<(128*idx[k]) for k,v in data.items())
    text=f"""open Ledger

def expected : Report := ⟨true,
  {dots.huge(z)},
  {cost}⟩

theorem expected_eq :
    confirms (aggregate Radial.all Singlet.terms (unroll Singlet.result.1)) expected := by
  decide +kernel

theorem certified_price :
    Comes codes expected (fun w => (Spins.scale:ℝ) *
      margin Singlet.terms (unroll Singlet.result.1) (profile w)) :=
  Spins.replace (all_ok.report Singlet.terms (unroll Singlet.result.1)) expected_eq
"""
    measures.emit("Price",["Measures.All","TraceWorld","Tiled.SingletWaves","Tiled.SingletBounds"],text)


if __name__=="__main__":
    write()
