module

public import XXZ.BandsControls
public import XXZ.BandsAvg

/-!
# Validated univariate data through shell 22 and harmonic 25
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

def Within (n I : ℕ) := 6 ≤ n ∧ n ≤ 24 ∧ I < 2^n ∧ (n=6 ∨ I < 4)

theorem Within.knot (h : Within n I) {k : ℕ} (hk : k ≤ 25) : narrow (n+2) (k*(I+1)*4) := by
  obtain ⟨h₁,h₂,_,h⟩ := h
  apply narrow_grid (by omega)
  rcases h with e|hi
  · exact Or.inl (by omega)
  exact Or.inr (Nat.mul_le_mul_right 4 (Nat.mul_le_mul hk (by omega : I+1 ≤ 4)))

theorem Within.mark (h : Within n I) {k : ℕ} (hk : k ≤ 5) : narrow (n+4) (k*(I+1)*16) := by
  obtain ⟨h₁,h₂,_,h⟩ := h
  apply narrow_grid (by omega)
  rcases h with e|hi
  · exact Or.inl (by omega)
  exact Or.inr ((Nat.mul_le_mul_right 16 (Nat.mul_le_mul hk (by omega : I+1 ≤ 4))).trans (by decide))

theorem Within.control (h : Within n I) (i : Tap) {k : ℤ} (hk : k.natAbs ≤ 25) :
    |control (2^n) I i k - ctrlReal n I i k| ≤ 16/10^27 :=
  ctrl_bound n I i k (h.knot hk)

theorem Within.integral (h : Within n I) (i : Tap) {k : ℤ} (hk : k.natAbs ≤ 5) :
    |line (2^n) I i k - avgReal n I i k| ≤ 2/10^21 := by
  have he := avg_bound n I k.natAbs i h.1 hk (h.mark hk)
  unfold line at *
  simpa only [harm_natAbs,avgReal] using he

theorem control_bound (m I : ℕ) (i : Tap) (k : ℤ) : |control m I i k| ≤ 16 := by
  have hh := polar_error (u:=fun j => harm k (stretch m I (knot j)))
    (v:=fun _ => 0) (d:=1) (fun j => by rw [sub_zero]; exact harm_bounds ..) i
  have hv : polar (fun _ => 0) i = 0 := by fin_cases i <;> norm_num [polar]
  rw [hv,sub_zero,mul_one] at hh
  exact hh

theorem product_approx (ha : |a| ≤ C) (hb : |b| ≤ C) (hu : |a-u| ≤ d) (hv : |b-v| ≤ d) :
    |a*b-u*v| ≤ 2*C*d+d^2 := by
  have hc : 0 ≤ C := (abs_nonneg _).trans ha
  have hd : 0 ≤ d := (abs_nonneg _).trans hv
  have hl := mul_le_mul hu hb (abs_nonneg _) hd
  have hm := mul_le_mul ha hv (abs_nonneg _) hc
  have hn := mul_le_mul hu hv (abs_nonneg _) hd
  rw [show a*b-u*v = (a-u)*b+a*(b-v)-(a-u)*(b-v) by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  linarith only [hl,hm,hn]

theorem average_approx (ha : |a-u| ≤ d) (hb : |b-v| ≤ d) :
    |(a+b)/2 - (u+v)/2| ≤ d := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]

end XY.Square.Bands
