module

public import XXZ.BandsWithin

/-!
# Rigorous endpoint bounds for the inverse dispersion on a full cell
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

def bottom (n I J : ℕ) : ℤ :=
  2*(precision:ℤ) - (enclosure n I).hi - (enclosure n J).hi

def topGap (n I J : ℕ) : ℤ :=
  2*(precision:ℤ) - (enclosure n (I+1)).lo - (enclosure n (J+1)).lo

def envelope (n I J : ℕ) :=
  let a := frac (bottom n I J)/2
  let b := frac (topGap n I J)/2
  if 10 ≤ n then secant a b else hermite a b

theorem coordinate_bounds (hi : Within n I) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    cos (π*stretch (2^n) I x) ∈ Set.Icc (frac (enclosure n (I+1)).lo)
      (frac (enclosure n I).hi) := by
  apply cut_bounds hi.2.2.1 hx
  · have hh := (encloses n I).2
    rw [frac,le_div_iff₀ prec_pos,stretch,add_zero,mul_div_assoc',mul_comm _ (precision:ℝ)]
    exact hh
  have hh := (encloses n (I+1)).1
  rw [frac,div_le_iff₀ prec_pos,stretch,mul_div_assoc',mul_comm _ (precision:ℝ),
    ← Nat.cast_one (R:=ℝ),← Nat.cast_add]
  exact hh

theorem gap_bounds (hi : Within n I) (hj : Within n J) :
    Between (2^n) I J (frac (bottom n I J)/2) (frac (topGap n I J)/2) := by
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := coordinate_bounds hi hx
  obtain ⟨h₃,h₄⟩ := coordinate_bounds hj hy
  simp only [bottom,topGap,frac,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,sub_div,
    mul_div_cancel_right₀ _ prec_pos.ne',dispersion,Set.mem_Icc] at *
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem envelope_covers (hi : Within n I) (hj : Within n J) (hb : 0 < bottom n I J) :
    (envelope n I J).covers (2^n) I J := by
  have ha : 0 < frac (bottom n I J)/2 :=
    half_pos (div_pos (by exact_mod_cast hb) prec_pos)
  have he := gap_bounds hi hj
  dsimp only [envelope]
  split
  · exact he.secant ha
  exact he.hermite ha

end XY.Square.Bands
