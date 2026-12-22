module

public import XXZ.DeletionGround

/-!
# The quadratic transfer count times any fixed positive power of the diameter
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Deletion

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Strand Crossing SwapTail
open Pulse.Iso

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}
  {E D : Finset (Y × Y)} {F G : Finset Y}
  {R : Config Y → Finset (Y × Y)} {e f : Y × Y} {h : ℝ}
variable {L N b₀ : ℕ} {p q : Parameters} {S T : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}
variable {j₀ M₀ : ℕ} {δ γ : ℝ}

omit [Fintype Y] in
theorem count_bound (h₁ : 1 ≤ t) (hf : Cloud.fee q ≤ t)
    (hc : t^17*(k+4:ℝ)^2 ≤ (F.card:ℝ)) : Cloud.fee q/F.card ≤ (t⁻¹)^8 := by
  have ht : 0 < t := by linarith
  have hh : t^17 ≤ (F.card:ℝ) :=
    (le_mul_of_one_le_right (pow_pos ht _).le (one_le_pow₀
      (show 1 ≤ (k+4:ℝ) by linarith [(Nat.cast_nonneg (α:=ℝ) k)]))).trans hc
  rw [div_le_iff₀ ((pow_pos ht _).trans_le hh),inv_pow,← div_eq_inv_mul,
    le_div_iff₀ (pow_pos ht _)]
  exact (mul_le_mul_of_nonneg_right hf (pow_pos ht _).le).trans
    ((show t*t^8 = t^9 by ring).trans_le ((pow_le_pow_right₀ h₁ (by decide : 9 ≤ 17)).trans hh))

omit [Fintype Y] in
theorem sized (ht : 1 ≤ t) (hr : 0 < r) (hc : Cloud.fee q ≤ t)
    (hf : 4096*Cloud.fee q ≤ t*r^4) (h : t^17*(k+4:ℝ)^2 ≤ (F.card:ℝ)) :
    Sized q k r t⁻¹ F := by
  have hp : 0 < t := by linarith
  have hz : (0:ℝ) < F.card := lt_of_lt_of_le (by positivity) h
  refine ⟨card_pos.mp (by exact_mod_cast hz),count_bound ht hc h,?_⟩
  unfold fine
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ (t⁻¹)^16*r^4 by positivity)
  apply le_trans _ h₁
  rw [show (t⁻¹)^16*r^4*(t^17*(k+4:ℝ)^2) = (k+4:ℝ)^2*(t*r^4) by field_simp]
  linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg (k+4:ℝ))]

theorem room (ht : 1 ≤ t) (hf : Cloud.fee p+1 ≤ t) (hn : t^17 = (n:ℝ)) (j : ℕ) :
    (Cloud.fee p+1)/Cloud.pop (Site (n^(j+1))) ≤ (t⁻¹)^8 := by
  have hp : 0 < t := by linarith
  have hh : (1:ℝ) ≤ n := hn ▸ one_le_pow₀ ht
  rw [div_le_iff₀ (Cloud.pop_pos _),inv_pow,← div_eq_inv_mul,le_div_iff₀ (pow_pos hp _)]
  change _ ≤ volume _
  rw [volume_eq,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right hf (pow_pos hp _).le).trans
  rw [show t*t^8 = t^9 by ring]
  apply (pow_le_pow_right₀ ht (by decide : 9 ≤ 17)).trans
  rw [hn]
  have ha : (n:ℝ) ≤ (n:ℝ)^(j+1) := le_self_pow₀ hh (by omega)
  nlinarith only [hh,ha,sq_nonneg ((n:ℝ)^(j+1))]

theorem within (ht : 1 ≤ t) (hf : 4/t < δ) (hn : t^17 = (n:ℝ)) (j : ℕ) :
    (t⁻¹)^(17*(j+1)+1)*((↑(n^(j+1):ℕ):ℝ)+3) < δ := by
  have hp : 0 < t := by linarith
  have hh : (1:ℝ) ≤ n := hn ▸ one_le_pow₀ ht
  apply lt_of_le_of_lt _ hf
  rw [inv_pow,← div_eq_inv_mul,pow_succ t,pow_mul t,hn,Nat.cast_pow]
  have h₁ := one_le_pow₀ hh (n:=j+1)
  field_simp
  linarith only [h₁]

end XY.Square.Deletion
