module

public import XXZ.PanelWave

/-!
# Independent stripe bridges meet without double occupation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Stripe

open Blocks Finset
open scoped Fin.CommRing
variable {m : ℕ} [NeZero m]

theorem seam_empty (u : Bridge m → ℝ) {x y : Panel m} {b : Cell} (hb : b ≠ 0)
    (h : ∀ p q, drawing p x = true → drawing q y = false) :
    joint (tile (wave u)) (origin x) (origin y + chunk (W m) (H m) b) = 0 := by
  let v := origin y + chunk (W m) (H m) b
  have he : code (W m) (H m) v = (b,y) := by
    unfold v
    rw [code_chunk,high_origin,low_origin,zero_add]
  have hi : high (W m) (H m) v ≠ 0 := by rw [show high (W m) (H m) v = b from congrArg Prod.fst he]; exact hb
  have hl : low (W m) (H m) v = y := congrArg Prod.snd he
  change joint _ _ v = 0
  rw [joint,(tile_seam _ _ _ hi).2,hl]
  by_cases hx : ∀ p, drawing p x = false
  · rw [wave_empty u hx,zero_mul,Complex.zero_re]
  push Not at hx
  obtain ⟨p,hp⟩ := hx
  rw [wave_empty u (h p · (by simpa using hp)),mul_zero,Complex.zero_re]

omit [NeZero m] in
theorem inside_h (x : Fin (W m)) (y : Fin (H m)) (hx : x.val+1 < W m) :
    origin (x,y) + step false = origin ((⟨x.val+1,hx⟩ : Fin (W m)),y) := by
  ext <;> simp [origin,step]

theorem hard_row (u : Bridge m → ℝ) (x : Fin (W m)) (y : Fin (H m)) :
    joint (tile (wave u)) (origin (x,y)) (origin (x,y) + step false) = 0 := by
  by_cases hx : x.val+1 < W m
  · rw [inside_h _ _ hx,tile_same]
    exact wave_forbidden _ fun p => bit_other x.val (height p.val y.val)
  have h₁ : x.val+1 = W m := by omega
  have he : origin (x,y) + step false =
      origin ((0:Fin (W m)),y) + chunk (W m) (H m) (1,0) := by
    ext <;> simp [origin,step,chunk]; exact_mod_cast h₁
  rw [he]
  apply seam_empty _ (by simp)
  intro p q
  have hp := height_bound p.val y.val
  have hq := height_bound q.val y.val
  change bit (height p.val y.val) x.val = true → bit (height q.val y.val) 0 = false
  simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not]
  unfold W at h₁ hp hq
  unfold height at hp hq ⊢
  omega

theorem hard_col (u : Bridge m → ℝ) (x : Fin (W m)) (y : Fin (H m)) :
    joint (tile (wave u)) (origin (x,y)) (origin (x,y) + step true) = 0 := by
  by_cases hy : y.val+1 < H m
  · have he : origin (x,y) + step true = origin (x,(⟨y.val+1,hy⟩ : Fin (H m))) := by
      ext <;> simp [origin,step]
    rw [he,tile_same]
    exact wave_forbidden _ fun p => bit_next _ _ _ (height_step p y.val y.isLt)
  have h₁ : y.val+1 = H m := by omega
  have he : origin (x,y) + step true =
      origin (x,(0:Fin (H m))) + chunk (W m) (H m) (0,1) := by
    ext <;> simp [origin,step,chunk]; exact_mod_cast h₁
  rw [he]
  apply seam_empty _ (by simp)
  intro p q
  have hs := height_step p y.val y.isLt
  rw [h₁,(height_closed p).2] at hs
  change bit (height p.val y.val) x.val = true → bit (height q.val 0) x.val = false
  rw [(height_closed q).1]; exact bit_next _ _ _ hs

theorem hard {u : Bridge m → ℝ} (hu : mass (wave u) = 1) : HardSquare (avg (wave u)) := by
  apply tile_hard hu
  rintro ⟨x,y⟩ (_|_)
  · exact hard_row u x y
  exact hard_col u x y

end XY.Square.Stripe
