module

public import XXZ.ShearHole
public import XY.TrialEstimate

/-!
# Finite error budgets under injective occupation changes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {X : Type} {u v : Wave X} {σ : Config X} {P Q : Config X → Prop}
  {S T : Finset (Config X)} {r a b : ℝ} {ψ : Wave (Site L)}

def wt (u : Wave X) (S : Finset (Config X)) := ∑ σ ∈ S, ‖u σ‖^2

def Sure (u : Wave X) (r : ℝ) (P : Config X → Prop) :=
  ∀ T : Finset (Config X), (∀ σ ∈ T, ¬P σ) → wt u T ≤ r

theorem wt_pos (u : Wave X) (S : Finset (Config X)) : 0 ≤ wt u S :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem wt_mono (u : Wave X) (h : S ⊆ T) : wt u S ≤ wt u T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem Sure.valid (u : Wave X) (h : ∀ σ, P σ) : Sure u 0 P := by
  intro T hT
  rw [eq_empty_of_forall_notMem (fun i hi => hT i hi (h i))]
  simp [wt]

theorem Sure.mono (h : Sure u r P) (ha : r ≤ a) (hp : ∀ σ, P σ → Q σ) :
    Sure u a Q := fun T hT => (h T fun i hi => mt (hp i) (hT i hi)).trans ha

theorem Sure.pos (h : Sure u r P) : 0 ≤ r :=
  (wt_pos u ∅).trans (h ∅ (by simp))

theorem Sure.mix (h : Sure u a P) (h' : Sure u b Q) : Sure u (a+b) (fun σ => P σ ∧ Q σ) := by
  intro T hT
  unfold wt
  rw [← sum_filter_add_sum_filter_not T (fun i => ¬P i)]
  apply add_le_add
  · exact h _ fun i hi => (mem_filter.mp hi).2
  exact h' _ fun i hi hq => hT i (mem_filter.mp hi).1 ⟨not_not.mp (mem_filter.mp hi).2,hq⟩

theorem Sure.bunch {ι : Type} (U : Finset ι) (H : ι → Config X → Prop)
    (h : ∀ i ∈ U, Sure u a (H i)) : Sure u (U.card * a) (fun σ => ∀ i ∈ U, H i σ) := by
  induction U using Finset.induction_on with
  | empty => simpa using (Sure.valid u (P:=fun _ => True) (fun _ => trivial))
  | @insert i U hi ih =>
    have hu := h i (mem_insert_self ..)
    have hv := ih (fun j hj => h j (mem_insert_of_mem hj))
    apply (hu.mix hv).mono
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]; linarith
    intro σ hσ
    simpa only [forall_mem_insert] using hσ

theorem Sure.carry (h : Sure u b P) (e : Equiv.Perm (Config X))
    (_hc : 0 ≤ c) :
    Sure u (c^2*b) (fun σ => ‖u σ‖ ≤ c * ‖u (e σ)‖ → P (e σ)) := by
  intro T hT
  have hd (i) (hi : i ∈ T) := not_imp.mp (hT i hi)
  have hp : wt u (T.map e.toEmbedding) ≤ b := by
    apply h
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (hd j hj).2
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  rw [wt,wt,sum_map,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hd i hi).1 _

theorem Sure.under (h : Sure u b P) (h' : Sure u a Q)
    (e : Equiv.Perm (Config X)) (hc : 0 ≤ c)
    (he : ∀ σ, Q σ → ‖u σ‖ ≤ c * ‖u (e σ)‖) :
    Sure u (a+c^2*b) (fun σ => Q σ ∧ P (e σ)) :=
  (h'.mix (h.carry e hc)).mono le_rfl (fun i hi => ⟨hi.1,hi.2 (he i hi.1)⟩)

end XY.Square.SwapTail
