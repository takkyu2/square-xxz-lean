module

public import XXZ.BandsNumer

/-!
# Clearing every spectral denominator without a restriction on the energy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Factor

open Finset SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {w m n k : ℕ} {a b x y : ℤ} {u v t r s : ℝ}

def unitPrice : ℕ := 2^64

def reads (f : Data) : Values := fun i => present f (4+i.val) / unitPrice

def amounts (f : Data) : Rates :=
  ⟨present f 0 / unitPrice,present f 1 / unitPrice,present f 2 / unitPrice,present f 3 / unitPrice⟩

def inverse1 (x : ℝ) := 961+10000*(x*x)
def inverse2 (x : ℝ) := 361+625*(x*x)
def inverse3 (x : ℝ) := 961+400*(x*x)
def inverse4 (x : ℝ) := 3249+400*(x*x)

def denominator (x : ℝ) := inverse1 x*inverse2 x*inverse3 x*inverse4 x

theorem den_pos (x : ℝ) : 0 < denominator x := by
  have h := mul_self_nonneg x
  unfold denominator inverse1 inverse2 inverse3 inverse4
  positivity

theorem frequencies (x : ℝ) :
    channel 3 x = 10000*x/inverse1 x ∧ channel 4 x = 625*x/inverse2 x ∧
    channel 5 x = 400*x/inverse3 x ∧ channel 6 x = 400*x/inverse4 x := by
  have h := mul_self_nonneg x
  norm_num [channel,frequency,Lines.kernel,inverse1,inverse2,inverse3,inverse4]
  repeat' constructor
  all_goals field_simp; ring

theorem curve_price (f : Data) (x : ℝ) :
    curve (reads f) x = (present f 4 + present f 5*x^2 + present f 6*x^4 +
      present f 7*(10000*x/inverse1 x) + present f 8*(625*x/inverse2 x) +
      present f 9*(400*x/inverse3 x) + present f 10*(400*x/inverse4 x))/unitPrice := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := frequencies x
  have ha : channel 0 x = 1 := by norm_num [channel]
  have hb : channel 1 x = x^2 := by norm_num [channel]
  have hc : channel 2 x = x^4 := by norm_num [channel]
  simp only [curve,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Slot,Fin.sum_univ_succ]
  norm_num [reads,h₁,h₂,h₃,h₄,ha,hb,hc]
  ring

theorem numerator_real (f : Data) (x : ℝ) :
    numer (present f) x = ((amounts f).inv-x*(curve (reads f) x-(amounts f).odd x)) *
      unitPrice * denominator x := by
  rw [curve_price]
  let a := inverse1 x
  let b := inverse2 x
  let c := inverse3 x
  let d := inverse4 x
  have hp := mul_self_nonneg x
  have ha : 0 < a := by unfold a inverse1; positivity
  have hb : 0 < b := by unfold b inverse2; positivity
  have hc : 0 < c := by unfold c inverse3; positivity
  have hd : 0 < d := by unfold d inverse4; positivity
  have hu : (0:ℝ) < unitPrice := by unfold unitPrice; positivity
  simp only [numer,amounts,Rates.odd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,denominator]
  generalize h₁ : inverse1 x = a₁
  generalize h₂ : inverse2 x = a₂
  generalize h₃ : inverse3 x = a₃
  generalize h₄ : inverse4 x = a₄
  unfold a at ha
  unfold b at hb
  unfold c at hc
  unfold d at hd
  rw [h₁] at ha
  rw [h₂] at hb
  rw [h₃] at hc
  rw [h₄] at hd
  unfold inverse1 at h₁
  unfold inverse2 at h₂
  unfold inverse3 at h₃
  unfold inverse4 at h₄
  rw [h₁,h₂,h₃,h₄]
  field_simp
  ring

theorem majorizes {f : Data} (hf : bounded f) {a b : ℕ} (hc : check f a b) (hi : 0 ≤ f 0) :
    Majorizes (amounts f) (reads f) := by
  constructor
  · exact div_nonneg (by exact_mod_cast hi : (0:ℝ) ≤ f 0) (Nat.cast_nonneg _)
  intro u hu
  have hh := check_sound hf hc hu.le
  rw [numerator_real] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hh (den_pos u))
    (by unfold unitPrice; positivity))

end XY.Square.Bands.Factor
