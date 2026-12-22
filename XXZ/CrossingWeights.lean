module

public import XXZ.CrossingBlock

/-!
# Positive balancing weights and the sum over directed single moves
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crossing

open Upper Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {p : ℂ[X]} {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}

theorem full_commute (h : ∀ x ∈ l, ∀ y ∈ m, x ≠ y) (i j : Bool) :
    Commute (full i l) (full j m) := by
  induction l with
  | nil => rw [full]; exact Commute.one_left _
  | cons x l ih =>
    rw [full]
    apply Commute.mul_left _ (ih fun a ha => h a (by simp [ha]))
    have hx : ∀ y ∈ m, x ≠ y := h x (by simp)
    clear ih h
    induction m with
    | nil => rw [full]; exact Commute.one_right _
    | cons y m ig =>
      rw [full]
      exact Commute.mul_right (ladder_commute (hx y (by simp)) i j) (ig fun a ha => hx a (by simp [ha]))

theorem first_pos (hu : ∀ τ, 0 < (u τ).re) (hv : 0 ≤ u) (hl : 0 < l.length)
    (he : ((full i l * B) *ᵥ u) σ ≠ 0) : 0 < ((lin i l *ᵥ u) σ).re := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    rw [full,mul_assoc,← mulVec_mulVec,ladder_apply] at he
    split at he
    next hx =>
      rw [lin,add_mulVec,Pi.add_apply,Complex.add_re,ladder_apply,ite_eq_left hx]
      exact add_pos_of_pos_of_nonneg (hu _) (Complex.nonneg_iff.mp (lin_pos i l _ hv σ)).1
    contradiction

theorem balance (hv : 0 ≤ u)
    (ha : a = ((lin false m *ᵥ u) σ).re) (hb : b = ((lin true l *ᵥ u) σ).re) :
    (((-a:ℂ) • lin true l + (b:ℂ) • lin false m) *ᵥ u) σ = 0 := by
  have hz (j : Bool) (t : List Y) : (((lin j t *ᵥ u) σ).re:ℂ) = (lin j t *ᵥ u) σ := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp (lin_pos j t _ hv σ)).2
  simp only [ha,hb,hz,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem lin_sum (l : List Y) (i : Bool) (v : Wave Y)
    (h : ∀ x ∈ l, ‖(ladder x i *ᵥ v) σ‖ ≤ a) :
    ‖(lin i l *ᵥ v) σ‖ ≤ l.length*a := by
  induction l with
  | nil => simp [lin]
  | cons x l ih =>
    rw [lin,add_mulVec,Pi.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ a]
    exact (norm_add_le ..).trans (add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy])))

theorem two_sum (h : ∀ x ∈ l, ∀ y ∈ m, ‖((ladder x true * ladder y false) *ᵥ v) σ‖ ≤ a) :
    ‖((lin true l * lin false m) *ᵥ v) σ‖ ≤ l.length*(m.length*a) := by
  rw [← mulVec_mulVec]
  apply lin_sum
  intro x hx
  have he (j : List Y) (hh : ∀ y ∈ j, ‖((ladder x true * ladder y false) *ᵥ v) σ‖ ≤ a) :
      ‖((ladder x true * lin false j) *ᵥ v) σ‖ ≤ j.length*a := by
    induction j with
    | nil => simp [lin]
    | cons y j ih =>
      rw [lin,mul_add,add_mulVec,Pi.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,add_comm _ a]
      exact (norm_add_le ..).trans (add_le_add (hh y (by simp)) (ih fun z hz => hh z (by simp [hz])))
  rw [mulVec_mulVec]
  exact he _ (h x hx)

end XY.Square.Crossing
