module

public import XXZ.ResponseRotation
public import XXZ.PerronLimit

/-!
# Uniform holomorphic extension of thermal ladder means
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

open Ribbon

structure Tube (A B : Op X) : Prop where
  hermA : A.IsHermitian
  hermB : B.IsHermitian
  ready : ∀ z ∈ disk, Pin.Ready (rot (beam A B z))

def packet (A B : Op X) (n : ℕ) (z : ℂ) := rot (exp (beam A B z) ^ n)

theorem exp_power (A : Op X) (n : ℕ) : exp A ^ n = exp (((n : ℝ):ℂ) • A) := by
  rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,Complex.coe_smul]

theorem Tube.family (h : Tube A B) (n : ℕ) : Family (packet A B n) := by
  have he : packet A B n = fun z => exp (((n : ℝ):ℂ) • beam (rot A) (rot B) z) := by
    funext z
    rw [packet,exp_power,rot_exp,rot_smul,beam,map_add,rot_smul,beam]
  refine ⟨?_,?_,?_⟩
  · rw [he]
    have hd : Differentiable ℂ (exp : Op X → Op X) :=
      fun _ => (exp_analytic _).differentiableAt
    exact hd.comp (by unfold beam; fun_prop : Differentiable ℂ
      (fun z => ((n:ℝ):ℂ) • beam (rot A) (rot B) z))
  · intro z hz
    rw [packet,map_pow,rot_exp]
    exact good_pow (by simpa using (h.ready _ hz).good (s:=1) zero_le_one) n
  refine ⟨_,herm_scaled (rot_herm h.hermA) n,?_⟩
  simp [he,beam]

theorem Tube.samples (h : Tube A B) (i : X) (b : Bool) (n : ℕ) :
    ∃ G, Smooth 10 G ∧ ∀ z ∈ small, (exp (beam A B z) ^ n).trace ≠ 0 →
      G z = Perron.traceRatio (beam A B z) (ladder i b) n := by
  obtain ⟨G,hG,he⟩ := (h.family n).smooth i b
  refine ⟨G,hG,fun z hz hn => ?_⟩
  rw [he z hz (by rwa [packet,rot_trace]),packet,← rot_ladder,rot_ratio]
  rfl

theorem Tube.trace_bound (h : Tube A B) (hz : z ∈ small) (d : Word X) (n : ℕ) :
    ‖Perron.traceRatio (beam A B z) (raw d) n‖ ≤ 6^d.length := by
  by_cases hn : (exp (beam A B z) ^ n).trace = 0
  · simp only [Perron.traceRatio,hn,div_zero,norm_zero]; positivity
  have hh := (h.family n).six hz (by rwa [packet,rot_trace]) d
  rwa [packet,← rot_taps,rot_ratio] at hh

end XY.Square.Response
