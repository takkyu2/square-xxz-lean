module

public import XXZ.PivotRead

/-!
# A fixed initial scale chosen in a maximizing phase
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pivot

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder
open Beacon

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}
  {d i l : ℕ} {N : ℤ}

def gauge (k i : ℕ) : Spot :=
  star (pointer k ^ (i+1)) * (Pulse.letter 0 false * pointer k ^ i)

theorem gauge_grade (k i : ℕ) : Grade 0 (gauge k i) := by
  have hl : Grade (-1) (Pulse.letter 0 false) := Grade.single 0 false
  have hh := (power_grade k (i+1)).adj.times (hl.times (power_grade k i))
  rwa [show -( -((↑(i+1:ℕ)):ℤ)) + (-1 + -(i:ℤ)) = 0 by omega] at hh

theorem gauge_value (ψ : Wave (Site L)) (k i : ℕ) :
    gain ψ k i = 2*(ev ψ (gauge k i L 0)).re := by
  simp only [gauge,gain,run,Pi.mul_apply,Pi.star_apply,Pi.pow_apply,pointer_zero,Pulse.letter,
    shiftMap,project_zero,zero_add,mulVec_mulVec,br_mul]
  rfl

theorem initial_box (hi : i < d) (he : Beacon.defect g k ≤ 7*tail k) :
    2*(amplitude g.state).re ≤ gain g.v k i + 112*d*tail k := by
  have ht : 0 < tail k := down_pos _
  have hh (j) (hj : j ≤ d) :
      len (g.v-run g.v k j) ≤ (d:ℝ)*(4*(7*tail k)) := by
    have h := chain (n:=j) (direction_le k g.L) (norm_one (α:=Op (Site g.L))).le
      g.unit (ε:=7*tail k) (by unfold Beacon.defect at he; linarith)
      (fun _ _ => by simp [adOp]; positivity)
    rw [one_pow,one_mulVec] at h
    rw [← neg_sub,len_neg]
    exact h.trans (by gcongr)
  rw [← g.ampl 0 false,← br_ev,show 112*(d:ℝ)*tail k = 4*(d*(4*(7*tail k))) by ring]
  exact swing (ladder_op_norm ..) (small g.unit _ _) (len_unit g.unit).le
    (hh _ hi) (hh _ hi.le)

theorem initial_phase (hp : (t,K,μ) ∈ Drive.regular) (hw : Minimizes t K μ ω)
    (hm : transverse ω = M t K μ) (d : ℕ) :
    ∀ᶠ k in atTop, ∀ i < d, M t K μ ≤
      2*measureAt t K μ ω (gauge k i) + 112*d*tail k := by
  obtain ⟨σ,-⟩ := source_series hp.1.1 (Drive.zone_of hp.1).bound hw hm
  filter_upwards [Beacon.phase hp hw hm σ] with k hk
  intro i hi
  have h := σ.evaluate hw (local_of_grade (gauge_grade k i)) (fun _ => 0)
  rw [← hm,transverse_eq hw.1.1]
  apply le_of_tendsto_of_tendsto ((Reach.amplitude_limit σ.tends).const_mul 2)
    ((h.const_mul 2).add_const _)
  filter_upwards [hk] with j hj
  simpa only [gauge_value] using initial_box hi hj

end XY.Square.Pivot
