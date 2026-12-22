module

public import XXZ.BandsRoot

/-!
# Half angles at rational multiples of pi on dyadic grids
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

def angleCos (m j : ℕ) := cos (π*j/m)

def lastAngle (n : ℕ) := if n ≤ 10 then 2^n else 400

def readAngle (data j : ℕ) : Radius :=
  let z := Nat.shiftRight data (136*j)
  let a := Nat.land z (2^114-1)
  ⟨a, a + Nat.land (Nat.shiftRight z 114) (2^22-1)⟩

def Valid (n data : ℕ) :=
  ∀ j ≤ lastAngle n, (readAngle data j).hull.fits (angleCos (2^n) j) ∧ closeHull (readAngle data j).hull

def angleTest (n prev data j : ℕ) : Bool :=
  let s := readAngle data j
  Nat.ble (s.high-s.low) (2^20) &&
    if j ≤ 2^n then positiveTest (readAngle prev j) s
    else negativeTest (readAngle prev (2^(n+1)-j)) s

def rowTest (n prev data : ℕ) := (List.range (lastAngle (n+1)+1)).all (angleTest n prev data)

theorem priorAngle (hj : J ≤ lastAngle (n+1)) :
    J ≤ 2^(n+1) ∧ (J ≤ 2^n → J ≤ lastAngle n) ∧
      (2^n < J → 2^(n+1)-J ≤ lastAngle n) := by
  by_cases hn : n ≤ 10
  · have hb : J ≤ 2^(n+1) := by
      unfold lastAngle at hj
      split at hj
      · exact hj
      exact hj.trans ((by norm_num : 400 ≤ 2^10).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [lastAngle,ite_eq_left hn]
    rw [pow_succ'] at hb ⊢
    omega
  have hh : 400 ≤ 2^n := le_trans (by norm_num : 400 ≤ 2^10) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [lastAngle,ite_eq_right hn]
  rw [lastAngle,ite_eq_right (by omega : ¬n+1 ≤ 10)] at hj
  rw [pow_succ']
  omega

theorem cos_half_node (hm : 0 < m) (hj : n ≤ m) :
    0 ≤ angleCos (2*m) n ∧ angleCos m n = 2*(angleCos (2*m) n)^2-1 := by
  have h : 2 * (π*n/((2*m:ℕ):ℝ)) = π*n/m := by push_cast; ring
  constructor
  · rw [angleCos]
    apply cos_nonneg_of_neg_pi_div_two_le_of_le
    · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hj) pi_pos.le]
  rw [angleCos,angleCos,← cos_two_mul,h]

theorem cos_cross (hj : J ≤ m) (hm : 0 < m) :
    angleCos m J = -angleCos m (m-J) := by
  rw [angleCos,angleCos,Nat.cast_sub hj,
    show π*((m:ℝ)-J)/m=π-π*J/m by field_simp,cos_pi_sub,neg_neg]

end XY.Square.Bands
