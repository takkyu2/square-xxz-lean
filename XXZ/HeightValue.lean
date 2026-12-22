module

public import XXZ.HeightMove

/-!
# Capped best insertion in a cell, with a common small floor
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Height

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {M : ℂ → Op Y}
  {α β γ δ : ℝ}
variable {L N : ℕ} {p q : Parameters} {S : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}
variable {j x y z : Site L} {σ τ : Config (Site L)} {t₀ K μ h E : ℝ}
variable {F G R T : Finset (Site L)} {m ℓ : ℕ} {D : ℝ}

def choices (ψ : Wave (Site L)) (j : Site L) (σ : Config (Site L)) (S : Finset (Site L)) :=
  (S.filter (fun y => toggle j σ y = false)).image fun y => min ‖ψ σ‖ ‖ψ (lift j y σ)‖

def value (ψ : Wave (Site L)) (j : Site L) (D : ℝ) (σ : Config (Site L)) (S : Finset (Site L)) :=
  (insert (D*‖ψ σ‖) (choices ψ j σ S)).max' (insert_nonempty _ _)

theorem floor_le : D*‖ψ σ‖ ≤ value ψ j D σ S := le_max' _ _ (mem_insert_self ..)

theorem value_pos (hD : 0 ≤ D) : 0 ≤ value ψ j D σ S :=
  (mul_nonneg hD (norm_nonneg _)).trans floor_le

theorem value_le (hD : D ≤ 1) : value ψ j D σ S ≤ ‖ψ σ‖ := by
  apply max'_le
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · exact mul_le_of_le_one_left (norm_nonneg _) hD
  obtain ⟨_,_,rfl⟩ := mem_image.mp ha
  exact min_le_left ..

theorem witness (h : D*‖ψ σ‖ < value ψ j D σ S) :
    ∃ y ∈ S, toggle j σ y = false ∧ value ψ j D σ S ≤ ‖ψ (lift j y σ)‖ := by
  have he : value ψ j D σ S ∈ insert (D*‖ψ σ‖) (choices ψ j σ S) := max'_mem ..
  obtain ⟨y,hy,ht⟩ := mem_image.mp ((mem_insert.mp he).resolve_left h.ne')
  exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,ht.symm.trans_le (min_le_right ..)⟩

theorem included (hy : y ∈ S) (he : toggle j σ y = false) :
    min ‖ψ σ‖ ‖ψ (lift j y σ)‖ ≤ value ψ j D σ S :=
  by
    apply le_max' (insert (D*‖ψ σ‖) (choices ψ j σ S))
    exact mem_insert_of_mem (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩,rfl⟩)

theorem anchor (hj : σ j = true) (he : j ∈ S) : ‖ψ σ‖ ≤ value ψ j D σ S := by
  simpa only [lift_eq,toggle_twice j σ,min_self] using
    (included (ψ:=ψ) (D:=D) he (show toggle j σ j = false by simp [toggle,hj]))

theorem low (hj : σ j = true) (hx : σ x = false) (he : x ∈ S)
    (hl : value ψ j D σ S < ‖ψ σ‖) : ‖ψ (lift j x σ)‖ ≤ value ψ j D σ S :=
  (min_le_iff.mp (included he (show toggle j σ x = false by rw [off (diff hj hx).symm,hx]))).resolve_left
    (not_le.mpr hl)

theorem return_ready (hc : 0 ≤ c) (he : c*D < 1)
    (hs : ‖ψ σ‖ ≤ c*value ψ j D σ S) (hn : ψ σ ≠ 0) :
    ∃ y ∈ S, Ready ψ c j σ y := by
  have h : D*‖ψ σ‖ < value ψ j D σ S := by
    by_contra! hw
    have ht := hs.trans (mul_le_mul_of_nonneg_left hw hc)
    rw [← mul_assoc] at ht
    exact (not_le.mpr (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) he)) ht
  obtain ⟨y,hy,hz,h₁⟩ := witness h
  exact ⟨y,hy,hz,hs.trans (mul_le_mul_of_nonneg_left h₁ hc)⟩

end XY.Square.Height
