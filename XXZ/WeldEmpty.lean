module

public import XXZ.WeldSheet

/-!
# Deleting column letters with zero probability from the physical tape
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace RailSystem

variable (p : RailSystem α I) (b b' : α → ℕ → ℤ)

theorem used {s : Rail α n} (hs : p.mix n s s ≠ 0) (i : Fin (n+1)) :
    p.R (s i) ≠ 0 := by
  intro h
  let D (x : α) : ℝ := if x = s i then 1 else 0
  have he : ∑ x, trace (p.L x * p.R x) * D x = 0 := by simp [D,h]
  have hn (t : Rail α n) (_ : t ∈ univ) : 0 ≤ p.mix n t t * D (t i) :=
    mul_nonneg (p.mix_psd n).diag_nonneg (by unfold D; split <;> norm_num)
  have hg := single_le_sum hn (mem_univ s)
  rw [p.singleton,he,show D (s i) = 1 by simp [D],mul_one] at hg
  exact hs (le_antisymm hg (p.mix_psd n).diag_nonneg)

theorem ignore (h : ∀ x, p.R x ≠ 0 → b x = b' x) (n : ℕ) :
    p.opening b n = p.opening b' n := by
  let d (u : α → ℕ → ℤ) := p.record (showRow (n := n) u)
  have eq : (d b).weight = (d b').weight := by
    funext s
    rw [Ensemble.weight,Ensemble.weight,sum_filter,sum_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases he : p.mix n t t = 0
    · simp [d,record,he]
    have ht : (d b).out t = (d b').out t := by
      change showRow b t = showRow b' t
      funext k j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => rw [show_at,show_at,h _ (p.used he i)]
    rw [ht]
    rfl
  have ew : (d b).words = (d b').words := by
    ext
    rw [Ensemble.present,Ensemble.present,eq]
  change (d b).trial = (d b').trial
  simp only [Ensemble.trial,eq,ew]

end RailSystem

namespace Bundle

variable (p : Bundle α I) (b b' : α → ℕ → ℤ)

theorem ignored (g : p.Ready) (h : ∀ x, p.R x ≠ 0 → b x = b' x) (n : ℕ) :
    p.strip g b n = p.strip g b' n := by
  refine (p.repaired g).ignore _ _ ?_ n
  rintro (x|z) hh
  · exact h x hh
  rfl

theorem counted (h : ∀ x, p.R x ≠ 0 → b x = b' x) (k) :
    p.column b k = p.column b' k := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : p.R i = 0
  · simp [hi]
  rw [h i hi]

end Bundle

end XY.Square.Weld
