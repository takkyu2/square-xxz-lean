module

public import XXZ.WeldJoin

/-!
# Transport through and away from a shared row
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Real

variable {X : Type} [AddCommGroup X] {h : ℕ}

namespace Trial

variable {f : Trial X} {s t : Tape X}

theorem hinge_plus (b : Bool) (hs : Short h s) (ht : Short h t) (he : s h = t h)
    {w : Tape X} (hw : Short (2*h) w) {u v}
    (hu : half b h w = u) (hv : half (!b) h w = v) :
    f.hinge h (sheet b h s t + w) =
      f.amp (s+u) * f.amp (t+v) / √(f.row h (s h + u h)) := by
  have h₀ : Short (2*h) (sheet b h s t + w) := by
    intro i hi; rw [Pi.add_apply,sheet_short b h s t i hi,hw i hi,zero_add]
  have h₁ : w h = u h := by rw [← hu,half_mid]
  rw [hinge,ite_eq_left h₀,Pi.add_apply,sheet_mid b he,h₁,half_add,half_add]
  have hl := sheet_left b hs he
  have hr := sheet_right b ht he
  cases b
  · simp only [Bool.not_false] at hr hv
    rw [hl,hr,hu,hv]
  · simp only [Bool.not_true] at hr hv
    rw [hl,hr,hu,hv,mul_comm]

theorem flux (hf : f.Fits h) (b : Bool) {w : Tape X} (hw : Short (2*h) w) {u v}
    (hu : half b h w = u) (hv : half (!b) h w = v) (F : Tape X → ℝ) :
    ∑ s ∈ (join hf).live, (join hf).amp s * (join hf).amp (s+w) * F (half b h s) =
      ∑ s ∈ f.live, f.amp s * f.amp (s+u) * F s *
        (f.entry h (s h) v / (√(f.row h (s h)) * √(f.row h (s h + u h)))) := by
  simp only [join]
  rw [joined_sum hf b]
  refine sum_congr rfl fun s hs => ?_
  rw [entry,sum_div,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  by_cases he : s h = t h
  · rw [ite_eq_left he,ite_eq_left he.symm,hinge_sheet b (hf _ hs) (hf _ ht) he,
      hinge_plus b (hf _ hs) (hf _ ht) he hw hu hv,sheet_left b (hf _ hs) he]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [ite_eq_right he,ite_eq_right (Ne.symm he),zero_div,mul_zero]

theorem interior (hf : f.Fits h) (b : Bool) {w : Tape X} (hw : Short (2*h) w) {u}
    (hu : half b h w = u) (hv : half (!b) h w = 0) (F : Tape X → ℝ) :
    ∑ s ∈ (join hf).live, (join hf).amp s * (join hf).amp (s+w) * F (half b h s) =
      ∑ s ∈ f.live, f.amp s * f.amp (s+u) * F s := by
  rw [flux hf b hw hu hv]
  refine sum_congr rfl fun s hs => ?_
  have he : u h = 0 := by rw [← hu,half_mid,← half_mid (!b) h w,hv,Pi.zero_apply]
  rw [he,add_zero,← sq,sq_sqrt (f.row_nn _ _),← row,div_self (f.row_pos h hs).ne',mul_one]

theorem interior_entry (hf : f.Fits h) (b : Bool) {w : Tape X} (hw : Short (2*h) w) {u}
    (hu : half b h w = u) (hv : half (!b) h w = 0) {i} (hi : i ≤ h) (x) :
    (join hf).entry (side b h i) x w = f.entry i x u := by
  simpa only [entry,half,ite_eq_left hi,mul_ite,mul_one,mul_zero] using
    interior hf b hw hu hv (fun s => if s i = x then 1 else 0)

theorem interior_jump (hf : f.Fits h) (b : Bool) {w : Tape X} (hw : Short (2*h) w) {u}
    (hu : half b h w = u) (hv : half (!b) h w = 0) :
    (join hf).jump w = f.jump u := by
  simpa only [jump,mul_one] using interior hf b hw hu hv (fun _ => 1)

def cross (f : Trial X) (h : ℕ) (x : X) (u v : Tape X) :=
  f.entry h x u * f.entry h x v / (√(f.row h x) * √(f.row h (x+u h)))

theorem at_seam (hf : f.Fits h) (b : Bool) {w : Tape X} (hw : Short (2*h) w) {u v}
    (hu : half b h w = u) (hv : half (!b) h w = v) (x) :
    (join hf).entry h x w = f.cross h x u v := by
  have he := flux hf b hw hu hv (fun s => if s h = x then 1 else 0)
  simp only [half_mid,mul_ite,mul_one,mul_zero] at he
  unfold entry
  rw [he,cross,entry,sum_mul,sum_div]
  refine sum_congr rfl fun s _ => ?_
  split
  next hx => rw [hx,mul_div_assoc]
  simp

theorem jump_sum (f : Trial X) (h : ℕ) (w : Tape X) (S : Finset X)
    (hs : ∀ s ∈ f.live, s h ∈ S) :
    f.jump w = ∑ x ∈ S, f.entry h x w := by
  unfold entry jump
  rw [sum_comm]
  exact sum_congr rfl fun s he => by simp [hs s he]

end Trial

end XY.Square.Weld
