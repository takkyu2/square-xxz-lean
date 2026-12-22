module

public import XXZ.KeelTest

/-!
# Combining two types of exceptional cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Keel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

omit [Fintype I] in
theorem union {P Q : I → X → Prop} (hw : ∀ x, 0 ≤ w x) (ha : 0 ≤ a)
    (hp : Priced w Z c (2*a) P) (hq : Priced w Z c (2*a) Q) :
    Priced w Z c a (fun i u => P i u ∨ Q i u) := by
  intro S
  have hh := Dawn.mix hw (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num) (hp S) (hq S)
  refine hh.le hw fun u => ?_
  have hs : Quay.count (fun i u => P i u ∨ Q i u) S u ≤ Quay.count P S u + Quay.count Q S u := by
    unfold Quay.count
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro i hi
    obtain ⟨hi,hi'⟩ := (@mem_filter _ (fun i => P i u ∨ Q i u)
      (fun _ => Classical.propDecidable _) _ _).mp hi
    rcases hi' with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hs
  rw [Nat.cast_add] at hv
  linarith only [mul_le_mul_of_nonneg_left hv ha]

theorem level (he : 2*l ≤ M.k) (h : M.e ≤ 1) (he' : 0 < M.e) :
    2*(effort M.e*(M.d*((2^l:ℕ):ℝ)^3)) ≤ 8 := by
  have hs := M.scene.shell
  rw [M.scene.size,Nat.cast_pow,Nat.cast_ofNat,← pow_mul] at hs
  have hh := M.scene.hd
  push_cast
  rw [← pow_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (by positivity) (effort_le he' h)) (by norm_num : (0:ℝ) ≤ 2)).trans (by
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (by omega : l*3 ≤ M.k*2)) hh.le
      linarith)

end XY.Square.Keel
