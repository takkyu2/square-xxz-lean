module

public import XXZ.CurvatureRadial

/-!
# Dimensionless longitudinal and transverse components at the marked sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}
variable {d : Regime U p} {o : Faint.Pts d.road} {J : Marks d κ} {b : Bool}
  {f g : ℂ → ℂ} {r₀ : Cell}

def realPart (p : Parameters) (v : ℂ) := 2*v.re/magnetization p
def transPart (p : Parameters) (v : ℂ) := -2*v.im/magnetization p

def longitudinal (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (i : κ) :=
  realPart p (value d J X Y (fun a => J a i) false)

def transverse (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (i : κ) :=
  transPart p (value d J X Y (fun a => J a i) false)

theorem parts (p : Parameters) (v : ℂ) :
    realPart p v ^ 2 + transPart p v ^ 2 = (2*‖v‖)^2 / magnetization p ^ 2 := by
  rw [realPart,transPart,div_pow,div_pow,← add_div,mul_pow (2:ℝ) ‖v‖,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem unit_bound (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (i : κ) :
    longitudinal d J X Y i ^ 2 + transverse d J X Y i ^ 2 ≤ 1 := by
  rw [longitudinal,transverse,parts]
  exact div_le_one_of_le₀ (pow_le_pow_left₀ (by positivity) (value_size ..) 2) (sq_nonneg _)

theorem transverse_nonneg (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p)
    (X : κ → ℝ) (hy : 0 ≤ Y) (i : κ) : 0 ≤ transverse d J X Y i :=
  div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (value_sign d J X hy _)) hm.le

theorem real_mul
    (hf : Curve d J X Y o false f) (hg : Curve d J X Y o true g)
    (hx : (x:ℂ) ∈ small) :
    (4*(f x*g x)/(magnetization p:ℂ)^2).re =
      realPart p (value d J X (x • Y) o false) ^ 2 +
      transPart p (value d J X (x • Y) o false) ^ 2 := by
  rw [parts,hf.real x hx,hg.real x hx,value_adj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
    ← Complex.ofReal_div,Complex.ofReal_re]
  ring

end XY.Square.Sources
