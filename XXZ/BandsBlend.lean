module

public import XXZ.BandsPolar
public import XXZ.BandsSpline

/-!
# Uniform bivariate interpolation of the dihedral harmonics
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

def control (m I : ℕ) (j : Tap) (k : ℤ) :=
  polar (fun i => harm k (stretch m I (knot i))) j

def blend (m I : ℕ) (k : ℤ) := casteljau (fun j => control m I j k)

def panelCoeff (m I J : ℕ) (p : Pin) := weave (control m I p.1) (control m J p.2)

def allowance (m : ℕ) (z : Cell) :=
  slack m z.1 + slack m z.2 + slack m z.1 * slack m z.2

theorem blend_error (m I : ℕ) (k : ℤ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |harm k (stretch m I x) - blend m I k x| ≤ slack m k := by
  rw [harm_stretch]
  apply le_trans _ (rate_bound m k)
  apply cosine_error _ hx
  intro i
  rw [← harm_stretch]
  exact polar_hits _ i

theorem product_error {e q : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |a-u| ≤ e) (hd : |b-v| ≤ q) : |a*b-u*v| ≤ e+q+e*q := by
  have ee : 0 ≤ e := (abs_nonneg _).trans hc
  have eq : 0 ≤ q := (abs_nonneg _).trans hd
  rw [show a*b-u*v = (a-u)*b+a*(b-v)-(a-u)*(b-v) by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  apply add_le_add _ (mul_le_mul hc hd (abs_nonneg _) ee)
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb).trans hc)
    ((mul_le_of_le_one_left (abs_nonneg _) ha).trans hd)

theorem woven_error {f g f' g' : ℤ → ℝ} (z : Cell) (hf : ∀ k, |f k| ≤ 1)
    (hg : ∀ k, |g k| ≤ 1) {d : ℤ → ℝ}
    (hh : ∀ k, |f k-f' k| ≤ d k) (hk : ∀ k, |g k-g' k| ≤ d k) :
    |weave f g z - weave f' g' z| ≤ d z.1+d z.2+d z.1*d z.2 := by
  have hu i j := product_error (hf i) (hg j) (hh i) (hk j)
  rw [weave,weave,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [show f z.1*g z.2+f z.2*g z.1-(f' z.1*g' z.2+f' z.2*g' z.1) =
     (f z.1*g z.2-f' z.1*g' z.2)+(f z.2*g z.1-f' z.2*g' z.1) by ring]
  exact div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
    ((abs_add_le ..).trans (by linarith only [hu z.1 z.2,hu z.2 z.1]))

end XY.Square.Bands
