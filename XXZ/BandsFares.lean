module

public import XXZ.BandsSlots

/-!
# Pointwise price inequality and the costs of the three odd polynomials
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

structure Rates where
  inv : ℝ
  first : ℝ
  third : ℝ
  fifth : ℝ

def readout (v : Values) (w : Law) := ∑ k, v k * w (channel k)

def offPeak (v : Values) (x y : ℝ) (w : Law) := ∑ k, v k * lite x y w k

def curve (v : Values) : ℝ → ℝ := ∑ k, v k • channel k

theorem curve_eval (v : Values) (w : Law) : w (curve v) = readout v w := by
  simp only [curve,readout,map_sum,map_smul,smul_eq_mul]

theorem offPeak_eq (v : Values) (x y : ℝ) (w : Law) :
    offPeak v x y w =
      readout v w - (if x = 0 ∧ y = 0 then v 0 * w 1 else 0) := by
  have he (k : Slot) :
      v k * lite x y w k = v k * w (channel k) -
        (if k = 0 then if x = 0 ∧ y = 0 then v k * w 1 else 0 else 0) := by
    by_cases h : k = 0
    · subst k
      by_cases e : x=0 ∧ y=0 <;> simp [lite,erased,channel_zero,e]
    simp [lite,h]
  simp only [offPeak,he,sum_sub_distrib,readout,sum_ite_eq',mem_univ,ite_true]

def Rates.odd (p : Rates) : ℝ → ℝ :=
  p.first • (fun x : ℝ => x^1) + p.third • (fun x : ℝ => x^3) + p.fifth • (fun x : ℝ => x^5)

def Rates.price (p : Rates) (M : Moments) (r x y : ℝ) :=
  p.first * expand M 1 x y + p.third * expand M 3 x y + p.fifth * expand M 5 x y +
    p.inv * (r/(8*(1-dispersion x y)))

structure Majorizes (p : Rates) (v : Values) : Prop where
  nonneg : 0 ≤ p.inv
  dominates : ∀ u, 0 < u → u * (curve v u - p.odd u) ≤ p.inv

theorem Sound.price (h : Sound M r x y w) {p : Rates} {v : Values} (hp : Majorizes p v)
    (hd : 0 < max x y) : readout v w ≤ p.price M r x y := by
  have he := (h.cap hd).majorant hp.nonneg hp.dominates
  rwa [curve_eval,Rates.odd,map_add,map_add,map_smul,map_smul,map_smul,h.one,h.three,h.five,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at he

theorem Controls.readout_le (h : Controls w) {v v' : Values} (hv : v ≤ v') :
    readout v w ≤ readout v' w :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hv k) (h.pos (channel_pos _))

theorem Sound.simple (h : Sound M r x y w) {v : Values} (hv : ∀ k, v k ≤ 10) :
    offPeak v x y w ≤ 30/max x y + 360000000 := by
  have he (k : Slot) :
      v k * lite x y w k ≤ if k = 0 then 30/max x y else 60000000 := by
    apply (mul_le_mul_of_nonneg_right (hv k) (h.nonnegative k)).trans
    by_cases e : k=0
    · rw [lite,ite_eq_left e,ite_eq_left e]
      refine (mul_le_mul_of_nonneg_left h.tail (by norm_num : (0:ℝ) ≤ 10)).trans_eq ?_
      ring
    rw [lite,ite_eq_right e,ite_eq_right e]
    linarith only [h.toControls.channel_cap e]
  refine (sum_le_sum (s:=univ) (fun k _ => he k)).trans ?_
  norm_num [Fin.sum_univ_succ,Slot]

end XY.Square.Bands
