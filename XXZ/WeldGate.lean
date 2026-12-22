module

public import XXZ.WeldDiag

/-!
# Collapsing the entire signed seam bound to one local matrix
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real
open scoped MatrixOrder

variable {I J C X : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype C] [AddCommGroup X]

namespace Ensemble

variable {p : Ensemble J X} {a : C × I → J} {v : I → Bool}
  {r : C → X} {h : ℕ} {u w : Tape X} {S : Finset X} {d t s : ℝ}

structure Gate (p : Ensemble J X) (a : C × I → J) (r : C → X)
    (v : I → Bool) (h : ℕ) (u : Tape X) (q : Moves I) : Prop where
  source : ∀ e ∈ q.edges, v e.1 = true
  rows : ∀ c i, p.out (a (c,i)) h = if v i then r c else r c + u h
  transition : ∀ c, ∀ e ∈ q.edges, p.out (a (c,e.2)) = p.out (a (c,e.1)) + u

theorem Gate.paid {q : Moves I} (g : p.Gate a r v h u q)
    (ha : Function.Injective a) (x : X) :
    |trace (p.cell a r x * q.op)| ≤ p.trial.entry h x u := by
  refine p.compress_match a ha q ?_ (fun c _ e he => g.transition c e he)
  intro c hc e he
  rw [g.rows,g.source e he,(mem_filter.mp hc).2]
  rfl

theorem Gate.weight {q : Moves I} (g : p.Gate a r v h u q)
    (ha : Function.Injective a) (ht : 0 < t) (x : X) :
    trace (p.cell a r x * priceDiag v t) ≤ weigh t (p.trial.row h x) (p.trial.row h (x+u h)) := by
  refine p.compress_price a ha ht ?_
  intro c hc i
  rw [g.rows,(mem_filter.mp hc).2]

theorem booked {q j : Moves I} (g : p.Gate a r v h u q) (e : p.Gate a r v h w j)
    (ha : Function.Injective a) (hc : ∀ c, r c ∈ S) (he : u h = w h)
    (ht : 0 < t) (hs : 0 < s) {K : Matrix I I ℝ} (hk : Kᴴ = -K)
    (hd : ∑ x ∈ S, weigh t (p.trial.row h x) (p.trial.row h (x+u h)) ≤ d) (y : ℝ) :
    fee s y d (p.compress a univ) q.op j.op (priceInv v t) K ≤
      2 * ∑ x ∈ S, p.trial.cross h x u w := by
  have hv := floor_vertical ht hs he (f := p.trial) (L := p.cell a r)
    (fun x _ => p.compress_psd a _) (fun x _ => g.paid ha x) (fun x _ => e.paid ha x)
    (diag_pos v ht) (inv_pos v ht) (diag_inv v ht) hk (fun x _ => g.weight ha ht x) hd y
  rwa [p.cell_sum a hc] at hv

end Ensemble

end XY.Square.Weld
