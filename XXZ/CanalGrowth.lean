module

public import XXZ.CanalStable

/-!
# Uniform first order norm bound at a single time
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (d : Frame L)

def operator (t K δ : ℝ) : Op (Site L) :=
  exp ((δ:ℂ) • Frost.diag d.V) * (1 + (δ:ℂ) • (primary d t K + excess d t K))

theorem atZero (t K : ℝ) : operator d t K 0 = 1 := by simp [operator]

theorem derivative (t K β : ℝ) :
    HasDerivAt (fun x : ℝ => operator d t K (x*β)) ((β:ℂ) • engine d t K) 0 := by
  let A := primary d t K + excess d t K
  have he : HasDerivAt (fun x : ℝ => exp (((x*β:ℝ):ℂ) • Frost.diag d.V))
      ((β:ℂ) • Frost.diag d.V) 0 := by
    simpa only [zero_smul,exp_zero,zero_mul,one_mul,Complex.coe_smul,smul_smul] using!
      hasDerivAt_exp_smul_const ((β:ℂ) • Frost.diag d.V) (0:ℝ)
  have ha : HasDerivAt (fun x : ℝ => 1 + ((x*β:ℝ):ℂ) • A) ((β:ℂ) • A) 0 := by
    simpa only [one_smul,one_mul,Complex.coe_smul,smul_smul] using!
      (((hasDerivAt_id' (0:ℝ)).smul_const ((β:ℂ) • A)).const_add (1:Op (Site L)))
  simpa [operator,engine,A,smul_add] using! he.mul ha

theorem growth (ha : Stable d t K a) (hb : 0 < β) (he : 0 < c) :
    ∀ᶠ n in atTop, ‖operator d t K (Disk.dt n * β)‖ ≤
      Real.exp (Disk.dt n * β * (Frost.top t K L + a + c)) := by
  simp_rw [mul_assoc (Disk.dt _) β]
  refine eventually_norm (X:=Site L) (a:=β*(Frost.top t K L+a))
    (c:=β*(Frost.top t K L+a+c))
    (f:=fun x => operator d t K (x*β)) (derivative d t K β)
    (by simp [atZero]) ?_ (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ he) hb)
  intro v hv
  rw [ev_smul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (ha v hv) hb.le

end XY.Square.Canal
