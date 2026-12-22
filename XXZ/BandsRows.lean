module

public import XXZ.BandsAngle

/-!
# Certification of a packed row from one preceding row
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

theorem Valid.next {prev data : ℕ} (h : Valid n prev) (ht : rowTest n prev data) :
    Valid (n+1) data := by
  intro j hj
  have hv : angleTest n prev data j := List.all_eq_true.mp ht j (List.mem_range.mpr (by omega))
  simp only [angleTest,Bool.and_eq_true,Nat.ble_eq] at hv
  obtain ⟨hw,ht⟩ := hv
  have hp := priorAngle hj
  refine ⟨?_,?_⟩
  · rw [pow_succ']
    split at ht
    · rename_i hh
      have hl := (h j (hp.2.1 hh)).1
      obtain ⟨hx,he⟩ := cos_half_node (by positivity) hh
      rw [he] at hl
      exact positiveTest_ok hl hx ht
    rename_i he
    have hy := hp.1
    have hh := hp.2.2 (lt_of_not_ge he)
    rw [pow_succ'] at hy hh ht
    rw [cos_cross hy (by positivity)]
    have hl := (h _ hh).1
    obtain ⟨hx,he'⟩ := cos_half_node (m:=2^n) (n:=2*2^n-j) (by positivity) (by omega)
    rw [he'] at hl
    exact negativeTest_ok hl hx ht
  simp only [closeHull,Radius.hull]
  omega

def initial := 2*precision

theorem valid_zero : Valid 0 initial := by
  intro j hj
  norm_num [lastAngle] at hj
  interval_cases j <;> norm_num [angleCos]
  · have he : readAngle initial 0 = ⟨2*precision,2*precision⟩ := by rfl
    rw [he]
    norm_num [Radius.hull,Hull.fits,closeHull,precision]
  have he : readAngle initial 1 = ⟨0,0⟩ := by rfl
  rw [he]
  norm_num [Radius.hull,Hull.fits,closeHull,precision]

end XY.Square.Bands
