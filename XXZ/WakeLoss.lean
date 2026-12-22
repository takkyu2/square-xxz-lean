module

public import XXZ.WakeTest

/-!
# Summable loss of credit for the failed starts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Wake

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {i j h₀ : ℕ}

def pay (i : ℕ) : ℝ := 1/2+1/2^(i+1)
def need (m e : ℝ) (i : ℕ) := m-18*e-e/2^i

theorem pay_lo (i : ℕ) : 1/2 ≤ pay i := le_add_of_nonneg_right (by positivity)
theorem pay_hi (i : ℕ) : pay i ≤ 1 := by
  unfold pay
  have h : (2:ℝ) ≤ 2^(i+1) := le_self_pow₀ (by norm_num) (by omega)
  linarith [(div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num) h)]

theorem pay_step (i : ℕ) :
    pay (i+1)*2^span i ≤ ((2:ℝ)^span i-27*limit i)*pay i := by
  have hv : 27*(limit i:ℝ) = 13824*strideR i := by
    unfold limit strideR; push_cast;ring
  have hu : 27*(limit i:ℝ)*pay i ≤ 13824*strideR i := by
    rw [← hv]; exact mul_le_of_le_one_right (by positivity) (pay_hi i)
  rw [sq]
  have hx : (pay i-pay (i+1))*strideR i = 16384 := by
    rw [pay,pay,expr,pow_succ,pow_succ]
    field_simp;ring
  linarith only [hu,congrArg (· * strideR i) hx,qpos i]

end XY.Square.Wake
