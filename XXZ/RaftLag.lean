module

public import XXZ.KeelFinish

/-!
# Testing the largest drop of component fraction across a tower
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Raft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {H G A b : ℝ} {o : ℕ} {D : Tower k p q}

def lag (_D : Tower k p q) (a : ℝ) (i : q.Blocks) (u : Story L N) :=
  ∃ z, loc q z = i ∧ ∃ x : Component u, share p u x (loc p z) + k*a < share q u x i

theorem lag_next (h : Split p q) (D : Tower k q r) (i : r.Blocks)
    (hl : lag (.next h D) a i u) :
    lag D a i u ∨ ∃ j, Kite.flag h a j u ∧ D.up j = i := by
  obtain ⟨z,rfl,x,hx⟩ := hl
  by_cases ht : Kite.flag h a (h.up (loc p z)) u
  · exact .inr ⟨_,ht,by rw [h.up_loc,D.at_mark]⟩
  have hc := Kite.child h (loc p z) x ht
  rw [h.up_loc] at hc
  push_cast at hx
  exact .inl ⟨z,rfl,x,by linarith⟩

theorem route_fee (h : 16*(8:ℝ)^k ≤ H) :
    8*Real.exp (-(H/2))*8^k ≤ 1 := by
  rw [Real.exp_neg, mul_comm 8, mul_assoc, ← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [Real.add_one_le_exp (H/2)])

omit [Fintype I] in
theorem trivial_rare {E : I → X → Prop} (hz : 0 ≤ Z)
    (ht : ∑ x, w x ≤ Z) (he : ∀ i x, ¬E i x) : Rare w Z H E := by
  intro S
  by_cases hs : S = ∅
  · simpa [hs,event] using ht
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
  have h (x : X) : ¬∀ j ∈ S, E j x := fun hh => he i x (hh i hi)
  simp only [event,ite_eq_right (h _),sum_const_zero]
  positivity

end XY.Square.Raft
