module

public import XXZ.BandsSeeds

/-!
# Reduction of arbitrary harmonics and enclosure of the endpoint and interior nodes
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

def reduceAngle (m j : ℕ) :=
  let r := j % (2*m)
  if r ≤ m then r else 2*m-r

theorem reduce_fit (m j : ℕ) (hm : 0 < m) :
    reduceAngle m j ≤ m ∧ angleCos m (reduceAngle m j) = angleCos m j := by
  have hu := Nat.mod_lt j (show 0 < 2*m by positivity)
  have h : angleCos m j = angleCos m (j%(2*m)) := by
    have he : π*j/m = π*(j%(2*m):ℕ)/m+((j/(2*m):ℕ):ℝ)*(2*π) := by
      have hv := congrArg (fun j : ℕ => (j:ℝ)) (Nat.mod_add_div j (2*m))
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hv
      field_simp
      linarith only [hv]
    rw [angleCos,he,cos_add_nat_mul_two_pi,angleCos]
  dsimp only [reduceAngle]
  split
  · exact ⟨by assumption,h.symm⟩
  refine ⟨by omega,?_⟩
  rw [h,angleCos,angleCos,Nat.cast_sub hu.le,Nat.cast_mul,Nat.cast_ofNat]
  rw [show π*(2*m-↑(j%(2*m)))/m=2*π-π*↑(j%(2*m))/m by field_simp,cos_two_pi_sub]

def enclosure (n j : ℕ) : Hull :=
  let i := reduceAngle (2^n) j
  if n ≤ 28 ∧ i ≤ lastAngle n then (readAngle (Seeds.bank n) i).hull
  else ⟨-(precision:ℤ),precision⟩

theorem encloses (n j : ℕ) : (enclosure n j).fits (angleCos (2^n) j) := by
  dsimp only [enclosure]
  split
  · rename_i h
    rw [← (reduce_fit (2^n) j (by positivity)).2]
    exact (Seeds.certified n h.1 _ h.2).1
  have hl : -(1:ℝ) ≤ angleCos (2^n) j := neg_one_le_cos _
  have hu : angleCos (2^n) j ≤ 1 := cos_le_one _
  simp only [Hull.fits,Int.cast_neg,Int.cast_natCast]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl prec_pos.le,
    mul_le_mul_of_nonneg_left hu prec_pos.le]

theorem node_angle (m I k d j : ℕ) (hd : 0 < d) :
    harm k (stretch m I (j/d:ℝ)) = angleCos (d*m) (k*(I*d+j)) := by
  rw [harm,stretch,angleCos]
  push_cast
  have hh : (d:ℝ) ≠ 0 := by positivity
  rw [show π*((I+j/(d:ℝ))/m)*k=π*(↑k*(↑I*↑d+↑j))/(↑d*↑m) by
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    have he : (d:ℝ)*(d:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hh
    linear_combination -π*(I:ℝ)*(m:ℝ)⁻¹*(k:ℝ)*he]

theorem knot_angle (n I k : ℕ) (i : Tap) :
    (enclosure (n+2) (k*(I*4+i.val))).fits (harm k (stretch (2^n) I (knot i))) := by
  rw [knot,← Nat.cast_ofNat (R:=ℝ) (n:=4),node_angle _ _ _ _ _ (by decide),
    show 4*2^n=2^(n+2) by ring]
  exact encloses ..

theorem mark_angle (n I k : ℕ) (j : Mark) :
    (enclosure (n+4) (k*(I*16+j.val))).fits (harm k (stretch (2^n) I (mark j))) := by
  rw [mark,← Nat.cast_ofNat (R:=ℝ) (n:=16),node_angle _ _ _ _ _ (by decide),
    show 16*2^n=2^(n+4) by ring]
  exact encloses ..

end XY.Square.Bands
