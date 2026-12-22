module

public import XXZ.WeldFlux

/-!
# Row increments for horizontal, vertical and boundary transfers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Real

variable {X : Type} [AddCommGroup X] {h : ℕ}

def mark (i : ℕ) (x : X) : Tape X := fun j => if j = i then x else 0

def send (i j : ℕ) (x : X) := mark i (-x) + mark j x

theorem short_mark {i} (hi : i ≤ h) (x : X) : Short h (mark i x) := by
  intro j hj
  simp [mark,show j ≠ i by omega]

theorem short_send {i j} (hi : i ≤ h) (hj : j ≤ h) (x : X) : Short h (send i j x) := by
  intro k hk
  rw [send,Pi.add_apply,short_mark hi _ _ hk,short_mark hj _ _ hk,add_zero]

theorem half_mark (b) {i} (hi : i ≤ h) (x : X) :
    half b h (mark (side b h i) x) = mark i x := by
  funext j
  by_cases hj : j ≤ h
  · have he : side b h j = side b h i ↔ j = i := by
      cases b <;> simp [side]; omega
    simp [half,hj,mark,he]
  simp [half,hj,mark,show j ≠ i by omega]

theorem half_off (b) {i} (hi : i < h) (x : X) :
    half (!b) h (mark (side b h i) x) = 0 := by
  funext j
  by_cases hj : j ≤ h
  · have he : side (!b) h j ≠ side b h i := by
      cases b <;> simp [side] <;> omega
    simp [half,hj,mark,he]
  simp [half,hj]

theorem half_seam (b h) (x : X) : half b h (mark h x) = mark h x := by
  simpa only [side_middle] using half_mark b (le_refl h) x

theorem half_send (b) {i j} (hi : i ≤ h) (hj : j ≤ h) (x : X) :
    half b h (send (side b h i) (side b h j) x) = send i j x := by
  rw [send,half_add,half_mark b hi,half_mark b hj,send]

theorem half_away (b) {i j} (hi : i < h) (hj : j < h) (x : X) :
    half (!b) h (send (side b h i) (side b h j) x) = 0 := by
  rw [send,half_add,half_off b hi,half_off b hj,add_zero]

namespace Trial

variable {f : Trial X}

theorem jump_neg (f : Trial X) (w : Tape X) : f.jump (-w) = f.jump w := by
  have ht (u : Tape X) : f.jump u = ∑ s ∈ f.live, ∑ t ∈ f.live,
      if t = s+u then f.amp s * f.amp t else 0 := by
    refine sum_congr rfl fun s _ => ?_
    by_cases he : s+u ∈ f.live
    · simp [he]
    simp [he,f.dead he]
  rw [ht,ht w,sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [← sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm (a := s+w),mul_comm]

theorem send_symm (f : Trial X) (i j) (x : X) : f.jump (send i j x) = f.jump (send j i x) := by
  rw [← jump_neg,show -send i j x = send j i x by
    funext k; simp only [send,Pi.neg_apply,Pi.add_apply,mark]; split_ifs <;> abel]

def Meets (f : Trial X) (U : Finset X) := ∀ s ∈ f.live, ∀ i, s i ∈ U

theorem join_meets (hf : f.Fits h) {U} (ha : f.Meets U) : (join hf).Meets U := by
  intro s hs i
  change s ∈ f.joined h at hs
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hs
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hu).1
  dsimp only [bindRows]
  split
  · exact ha u hu _
  split
  · exact ha v hv _
  exact hf u hu (h+1) (by omega) ▸ ha u hu (h+1)

theorem inside_site (hf : f.Fits h) (b) {i} (hi : i < h) (x : X) :
    (join hf).jump (mark (side b h i) x) = f.jump (mark i x) :=
  interior_jump hf b (short_mark (side_le b hi.le) x) (half_mark b hi.le x) (half_off b hi x)

theorem inside_link (hf : f.Fits h) (b) {i j} (hi : i < h) (hj : j < h) (x : X) :
    (join hf).jump (send (side b h i) (side b h j) x) = f.jump (send i j x) :=
  interior_jump hf b (short_send (side_le b hi.le) (side_le b hj.le) x)
    (half_send b hi.le hj.le x) (half_away b hi hj x)

theorem seam_site (hf : f.Fits h) {U} (ha : f.Meets U) (x : X) :
    (join hf).jump (mark h x) = ∑ y ∈ U, f.cross h y (mark h x) (mark h x) := by
  rw [jump_sum _ h _ U (fun s hs => join_meets hf ha s hs h)]
  exact sum_congr rfl fun y _ => at_seam hf false (short_mark (by omega) x)
    (half_seam _ _ _) (half_seam _ _ _) y

theorem seam_link (hf : f.Fits h) {U} (ha : f.Meets U) (b) {j} (hj : j < h) (x : X) :
    (join hf).jump (send h (side b h j) x) =
      ∑ y ∈ U, f.cross h y (send h j x) (mark h (-x)) := by
  rw [jump_sum _ h _ U (fun s hs => join_meets hf ha s hs h)]
  refine sum_congr rfl fun y _ => at_seam hf b (short_send (by omega) (side_le b hj.le) x) ?_ ?_ y
  · rw [send,half_add,half_seam,half_mark b hj.le,send]
  rw [send,half_add,half_seam,half_off b hj,add_zero]

end Trial

end XY.Square.Weld
