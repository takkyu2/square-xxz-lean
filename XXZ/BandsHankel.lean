module

public import XXZ.BandsWave

/-!
# The mixed spectral law satisfies all the finite Hankel tests at once
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open SwapTail
open Mirror Dots

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {n m : ℕ} {x y z i j : Site L} {A B : Op (Site L)}
  {ι : Type} [Fintype ι] {a : ι → Cell} {s : ι → ℝ}

def spatial (hg : Ground t K (2*K) L ψ) (z : ℝ) (f : ℝ → ℝ) (x : Cell) :=
  (1-z)*coeff hg false f x + z*coeff hg true f x

theorem spatial_sym (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (z : ℝ) : SquareSym (spatial hg z f) := by
  constructor <;> intro i j
  · rw [spatial,spatial,(coeff_sym hl ht hg hr false).flip,(coeff_sym hl ht hg hr true).flip]
  rw [spatial,spatial,(coeff_sym hl ht hg hr false).swap,(coeff_sym hl ht hg hr true).swap]

theorem spatial_invert (hl : Even (L+3)) (ht : 0 < t)
    (hg : Ground t K (2*K) L ψ) (hr : Regular f) (z : ℝ) (x : Cell) :
    ∑ p, (tone p (project L x)).re * blended hg z p f = volume L * spatial hg z f x := by
  simp only [blended,mix_apply,spatial,coeff,mul_add,mul_left_comm _ (1-z),mul_left_comm _ z,
    sum_add_distrib,← mul_sum,invert hl ht hg hr]

def rowForm (n : ℕ) (b : Bool) (v : ι → Note) (s : ι → ℝ) (F : Cell → ℝ) :=
  form s (fun i j => stripe n b F (v i) (v j))

theorem row_mix (hg : Ground t K (2*K) L ψ) (z : ℝ) (n : ℕ) (b : Bool) (v : ι → Note)
    (s : ι → ℝ) (f) :
    rowForm n b v s (spatial hg z f) =
      (1-z)*rowForm n b v s (coeff hg false f) + z*rowForm n b v s (coeff hg true f) := by
  simp only [rowForm,form,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [stripe,spatial]; ring

variable {ratio : ℝ}

theorem power_row (ht : 0 < t) (hk : 0 < K) (hz : ratio ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (b : Bool) (v : ι → Note) (s : ι → ℝ) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ {ψ : Wave (Site L)} (hg : Ground t K (2*K) L ψ),
      0 ≤ (-1:ℝ)^n * rowForm n b v s (fun x => mixedCost hg ratio x (2*n)) := by
  filter_upwards [place_large n v] with L hv hl ψ hg
  change 0 ≤ (-1:ℝ)^n * rowForm n b v s (spatial hg ratio (fun x => x^(2*n)))
  have he (q) := even_rp hl ht hk hg q hv (amp b s)
  simp only [to_stripe hl ht hg (power _)] at he
  rw [row_mix,mul_add,mul_left_comm _ (1-ratio),mul_left_comm _ ratio]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (he false)) (mul_nonneg hz.1 (he true))

theorem pole_row (ht : 0 < t) (hk : 0 < K) (hz : ratio ∈ Set.Icc (0:ℝ) 1)
    (hu : 0 < u) (b : Bool) (v : ι → Note) (s : ι → ℝ) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ {ψ : Wave (Site L)} (hg : Ground t K (2*K) L ψ),
      0 ≤ rowForm 0 b v s (spatial hg ratio (Lines.kernel u)) := by
  filter_upwards [place_large 0 v] with L hv hl ψ hg
  have he (q) := filter_rp hl ht hk hg q hu hv (amp b s)
  simp only [to_stripe hl ht hg (pole hu)] at he
  rw [row_mix]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (he false)) (mul_nonneg hz.1 (he true))

end XY.Square.Bands
