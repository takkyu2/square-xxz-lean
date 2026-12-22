module

public import XXZ.ResponseCompact
public import XXZ.TimeRotate

/-!
# Quarter rotation of ladder fields and preservation of the full trace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Response

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a c d C D E ε β u : ℝ} {b : Bool} {n k L : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}
variable {J : ℂ → Op X} {i j : X}

def phase (X : Type) [Fintype X] := Time.phases (fun _ : X => Complex.I)

theorem gate (X : Type) [Fintype X] : IsGate (phase X) :=
  Time.phase_gate (fun _ => Complex.norm_I)

def rot : Op X →+* Op X where
  toFun := act (phase X)
  map_one' := (gate X).one
  map_zero' := by simp [act]
  map_add' := act_add _
  map_mul' := (gate X).act_mul

theorem rot_smul (c : ℂ) (A : Op X) : rot (c • A) = c • rot A := act_smul _ _ _

theorem rot_adj (A : Op X) : rot Aᴴ = (rot A)ᴴ := act_adj _ _

theorem rot_herm (h : A.IsHermitian) : (rot A).IsHermitian := by
  rw [IsHermitian,← rot_adj,h.eq]

theorem rot_cont (X : Type) [Fintype X] : Continuous (rot (X:=X)) := by
  change Continuous (act (phase X))
  unfold act
  fun_prop

open scoped Matrix.Norms.Operator in
theorem rot_exp (A : Op X) : rot (exp A) = exp (rot A) := map_exp rot (rot_cont X) _

theorem rot_trace (A : Op X) : (rot A).trace = A.trace := by
  change ((phase X)ᴴ * A * phase X).trace = _
  rw [trace_mul_cycle,(gate X).rev,one_mul]

theorem rot_ratio (A B : Op X) : ratio (rot A) (rot B) = ratio A B := by
  rw [ratio,← map_mul,rot_trace,rot_trace,ratio]

theorem rot_ladder (i : X) (b : Bool) : rot (ladder i b) = arm i b := by
  have he := Time.phase_right (g:=fun _ : X => Complex.I) (fun _ => Complex.norm_I) [(i,b)]
  cases b <;> simpa [rot,phase,wordOp,wordPhase,arm,signed] using he

theorem rot_pair (i j : X) : rot (hop i j) = hop i j := by
  simp [hop,map_mul,rot_ladder,arm,signed,smul_smul]

def raw (d : Word X) : Op X := (d.map fun k => 1 + ladder k.1 k.2).prod

theorem rot_taps (d : Word X) : rot (raw d) = taps d := by
  induction d with
  | nil => simp [raw,taps]
  | cons i d ih =>
    change rot ((1 + ladder i.1 i.2) * raw d) = (1 + arm i.1 i.2) * taps d
    rw [map_mul,ih,map_add,map_one,rot_ladder]

end XY.Square.Response
