module

public import XXZ.AzimuthWindows

/-!
# Paying for the two radial iterations on consecutive scales
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave
open Strand

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

theorem Big.two (h : Big k) : 2 ≤ k := (by decide : 2 ≤ (128:ℕ)).trans h.high
theorem Big.many (h : Big k) : k ≤ k^6 := le_self_pow₀ (by have := h.two; omega) (by decide)
theorem Big.larger (_h : Big k) : k^6 ≤ (k+1)^6 := Nat.pow_le_pow_left (Nat.le_succ _) _
theorem Big.cap (h : Big k) (hc : C ≤ (2:ℝ)^k) (ha : 4*tail k ≤ a) :
    Limits (k^6) ((k+1)^6) ((k+1)^6) C (mesh k) (step k^4/2)
      (tail k) a (down (3*(k+1)^6)) := by
  have h₀ := h.high
  have h₁ := h.thin
  have h₂ := h.many
  have h₃ := h.larger
  refine ⟨h₃,le_rfl,down_pos _,down_le _,ha,?_,?_,?_,?_⟩
  · rw [tail,down_pow]; exact down_mono (by omega)
  · rw [tail,down_pow]; exact down_mono (by omega)
  · rw [tail,down_pow]
    have hb : (2:ℝ)^(k^6+(k+1)^6)*down (3*(k+1)^6) ≤ down (k^6/16*4+1) :=
      spend le_rfl (by omega)
    have hd : (2:ℝ)^(18*(k+1)^6+8)*mesh k ≤ down (k^6/16*4+1) :=
      spend le_rfl (by omega)
    exact (add_le_add hb hd).trans_eq (by rw [down,down,pow_succ]; ring)
  rw [tail,step,down_pow,down_pow,← mul_div_assoc,down_mul,le_div_iff₀ (by norm_num),
    mul_right_comm _ (mesh k) C, mul_right_comm _ (mesh k) 2]
  exact spend (n:=6*(4*(k+1)^6+2)+k+1) (by
    rw [pow_succ (2:ℝ) (6*(4*(k+1)^6+2)+k),pow_add (2:ℝ) (6*(4*(k+1)^6+2)) k]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by norm_num))
    (by omega)

theorem Big.price (h : Big k) (ht : 0 < t) (hc : C/t ≤ (2:ℝ)^k) :
    2^12*mesh k*C ≤ allowance (k+1)*t := by
  rw [← div_le_iff₀ ht,mul_div_assoc,mul_right_comm]
  have h₀ := h.high
  have h₁ := h.thin
  have h₂ := h.many
  have h₃ := h.larger
  have h₄ := h.next
  exact spend (n:=12+k) (by rw [pow_add]; exact mul_le_mul_of_nonneg_left hc (by positivity))
    (by omega)

theorem Big.ample (h : Big k) (hc : C ≤ (2:ℝ)^k) (hn : k ≤ n) :
    C / pop (Site (size n)) ≤ step k^8 := by
  have h₀ := h.high
  have h₁ := h.thin
  have h₂ := h.many
  have h₃ := h.larger
  have h₄ := Nat.pow_le_pow_left hn 10
  rw [step,down_pow,site_eq (h.two.trans hn),div_eq_mul_inv]
  exact spend hc (by omega)

theorem Big.price_small (h : Big k) :
    step k^32 * ((size (k+1):ℝ)+3) ≤ down k := by
  rw [step,down_pow,show (size (k+1):ℝ)+3 = 2^((k+1)^10) by
    exact_mod_cast size_eq (h.two.trans (Nat.le_succ _)),mul_comm]
  have h₁ := h.thin
  have h₂ := h.many
  have h₃ := h.larger
  have h₄ := h.next
  exact spend le_rfl (by omega)

end XY.Square.Azimuth
