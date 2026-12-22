module

public import XXZ.WeldStrip

/-!
# Linear population ledger for any legal strip
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

def occupied (k : ℕ) (x : ℕ → ℤ) : ℝ := if x k = 1 then 1 else 0

omit [Fintype α] in
theorem sum_count (b : α → ℕ → ℤ) (s : Rail α n) (k : ℕ) :
    count (showRow b s k) = ∑ i, occupied k (b (s i)) := by
  rw [count,Fin.sum_univ_castSucc]
  simp [occupied]

namespace RailSystem

variable (p : RailSystem α I) (b : α → ℕ → ℤ)

def filling (k : ℕ) := ∑ x, trace (p.L x * p.R x) * occupied k (b x)

theorem number (k : ℕ) (n) :
    ∑ s : Rail α n, p.mix n s s * count (showRow b s k) = (n+1:ℝ) * p.filling b k := by
  simp_rw [sum_count,mul_sum]
  rw [sum_comm]
  have he (i : Fin (n+1)) :
      ∑ s : Rail α n, p.mix n s s * occupied k (b (s i)) = p.filling b k :=
    p.singleton (fun x => occupied k (b x)) i
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; rfl

theorem pop {n} (hl : (p.opening b n).Legal) (c : ℝ) (k : ℕ) :
    (menu (n+1) c).pop (p.opening b n) k = c * ((n+1:ℝ) * p.filling b k) / p.size := by
  rw [pop_sum hl,← number p b k n]
  let q := p.record (showRow (n := n) b)
  change (∑ s ∈ q.trial.live, c * count (s k) * q.trial.amp s ^ 2) = _
  have he : (∑ s ∈ q.trial.live, c * count (s k) * q.trial.amp s ^ 2) =
      ∑ s, q.law s s * (c * count (q.out s k)) := by
    rw [← q.distribution (fun t => c * count (t k))]
    refine sum_congr rfl fun s _ => ?_
    rw [q.trial_sq,mul_comm]
  rw [he,mul_sum,sum_div]
  refine sum_congr rfl fun s _ => ?_
  simp only [q,record,Matrix.smul_apply,smul_eq_mul]
  ring

end RailSystem

namespace Bundle

variable (p : Bundle α I) (b : α → ℕ → ℤ)

def column (k : ℕ) := ∑ x, trace (p.L x * p.R x) * occupied k (b x)

theorem no_extra (g : p.Ready) (k) :
    (p.repaired g).filling (paint b) k = p.column b k := by
  rw [RailSystem.filling,Fintype.sum_sum_type]
  refine add_eq_of_eq_sub ?_
  change p.column b k = p.column b k - ∑ z, _
  rw [sum_eq_zero (by intro z _; rw [show paint (I := I) b (Sum.inr z) = 0 by rfl,
    show occupied k 0 = 0 by simp [occupied],mul_zero]),sub_zero]

theorem pop (g : p.Ready) {n} (hl : (p.strip g b n).Legal) (c : ℝ) (k) :
    (menu (n+1) c).pop (p.strip g b n) k =
      c * ((n+1:ℝ) * p.column b k) / p.Z := by
  rw [strip,(p.repaired g).pop (paint b) hl,p.repaired_size g,p.no_extra b g]

end Bundle

end XY.Square.Weld
