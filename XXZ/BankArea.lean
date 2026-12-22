module

public import XXZ.BankHalo

/-!
# Joint cost of a bounded neighborhood of a rounded jump
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bank

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {D : ℝ} {A : q.Blocks → Prop} {f : p.Blocks → Bool} {g : q.Blocks → Bool}
  {s : Tower k p q} {S : Finset q.Blocks}

theorem border_area (h : Scene p q ho n B k d β) (hg : Approx s A f g)
    (hD : (Reef.area p (A ∘ s.up) f:ℝ) ≤ D) (j : ℕ) :
    ((halo q (Reef.border q A g) j).card:ℝ)*B^2 ≤ (27:ℝ)^j * 2 * D := by
  rw [h.size]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (27:ℝ)^j*2))
  have hv := (halo_size q (Reef.border q A g) j).trans
    (Nat.mul_le_mul_left _ (Reef.border_size q A g))
  have hh : (2^k:ℕ)^2 = 4^k := by rw [← pow_mul,mul_comm,pow_mul]; rfl
  have hl := Nat.mul_le_mul_right ((2^k:ℕ)^2) hv
  rw [hh] at hl
  have hx := Nat.mul_le_mul_left ((27:ℕ)^j*2) hg.jump
  have hm := hl.trans ((show 27^j*(2*Reef.area q A g)*4^k =
      27^j*2*(4^k*Reef.area q A g) by ring).trans_le hx)
  rw [← hh] at hm
  exact_mod_cast hm

end XY.Square.Bank
