module

public import XXZ.TimeDuplex

/-!
# Uniform bounds and intertwining on the selected auxiliary sequence
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y a b D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Neel
variable {L : ℕ} {X : Type} [Fintype X] {g : X → ℂ} {z : ℂ}
  {R S : State → State} {U V : Op (Site L)}

open Pulse.Iso
variable {q : Selection.Box t K μ} {p : Selection.Series t K μ η}

def slice (P : TableFlow) (s : ℝ) : Joint := fun u => P u s

theorem slice_eq (q : Selection.Box t K μ) (s : ℝ) :
    slice (pair q) s = record (value q.v) (Upper.kernel q.H s) 1 := by
  funext u v
  rw [slice,record,at_zero,at_zero]
  rfl

theorem at_state (q : Selection.Box t K μ) : q.state = readAt 0 (value q.v) := by
  funext u
  rw [readAt,at_zero]; rfl

theorem acts_small {U : Op X} (hu : IsGate U) (w : Word X) :
    Upper.Small (act U (wordOp w)) 1 := by
  intro v
  rw [act,← mulVec_mulVec,← mulVec_mulVec,act_norm hu.adj]
  have he := Pulse.mass_bound (U *ᵥ v) (wordOp w)
  rw [act_norm hu] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (Pulse.word_norm _) 2) (mass_nonneg v))

theorem rotated_bound (hq : PureField q) (hk : Zone t K) {U : Op (Site q.L)}
    (hu : IsGate U) (hr : Executes R U) (hs : 0 ≤ s) (u v : Word Cell) :
    ‖both R (slice (pair q) s) u v‖ ≤ 1 := by
  rw [slice_eq,hr.record_eq,at_zero,at_zero]
  simpa only [mul_one,abs_one] using! (((acts_small hu (relabel (project q.L) u)).mul
    (hq.flow hk hs).small).mul (acts_small hu (relabel (project q.L) v))).ev_le q.unit

def Symmetry (R : State → State) (t K μ : ℝ) (L : ℕ) :=
  ∃ U : Op (Site L), IsGate U ∧ Preserves t K μ U ∧ Executes R U

theorem Approximates.slice_limit (hp : Approximates p P) (hs : 0 ≤ s) :
    Tendsto (fun i => slice (pair (p.p i)) s) atTop (𝓝 (slice P s)) :=
  tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr fun v => hp u v s hs

theorem speed_cont (t K μ : ℝ) : Continuous (zeroSpeed t K μ) := by
  exact continuous_pi (fun u => (continuous_layer continuous_const (continuous_apply u)).neg)

theorem Approximates.speed (hp : Approximates p P) (hr : Changes R)
    (he : ∀ i, Symmetry R t K μ (p.p i).L) (hs : 0 ≤ s) :
    both R (zeroSpeed t K μ (slice P s)) = zeroSpeed t K μ (both R (slice P s)) := by
  have hl := hp.slice_limit hs
  have hc := speed_cont t K μ
  refine tendsto_nhds_unique ((hr.both_cont.continuousAt.tendsto.comp (hc.continuousAt.tendsto.comp hl)).congr
    (f₂ := fun i => zeroSpeed t K μ (both R (slice (pair (p.p i)) s))) ?_)
    (hc.continuousAt.tendsto.comp (hr.both_cont.continuousAt.tendsto.comp hl))
  intro i
  obtain ⟨U,hu,hf,hx⟩ := he i
  simp only [Function.comp_apply,slice_eq,hx.speed_eq hu hf]

theorem Approximates.start (hp : Approximates p P) (hr : Changes R)
    (he : ∀ i, Symmetry R t K μ (p.p i).L) (u v : Word Cell) :
    both R (slice P 0) u v = R η (u++v) := by
  have hl := hr.both_cont.continuousAt.tendsto.comp (hp.slice_limit le_rfl)
  have ht := hr.cont.continuousAt.tendsto.comp p.tends
  apply tendsto_nhds_unique _
    (tendsto_pi_nhds.mp ht (u++v))
  apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl u) v).congr
  intro i
  obtain ⟨U,hu,_,hx⟩ := he i
  simp only [Function.comp_apply,slice_eq,Upper.kernel_zero,at_state,hx.zero_eq hu]

end Time

end XY.Square
