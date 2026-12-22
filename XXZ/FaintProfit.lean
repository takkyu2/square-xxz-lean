module

public import XXZ.FaintCost

/-!
# A one-edge quasi-invariance estimate for arbitrary near minimizers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Switch

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {m : Table (Site L)}

theorem bare_gain (ht : 0 < t) (hm : m ∈ ensembles (Site L))
    (he : ε ∈ Set.Icc (0:ℝ) 1) (y : Site L) (a : Bool) :
    Switch.score t K μ (Switch.blend ε (Diag.prob m) (edge L y a)) (edge L y a) -
      amount t K μ m (edge L y a) ≤
      (total t K μ L m - bottom (t,K,μ) L) + 24 * Switch.scale t K μ * ε := by
  let q := Switch.blend ε (Diag.prob m) (edge L y a)
  let c := Switch.score t K μ q (edge L y a) - amount t K μ m (edge L y a)
  let d := 3 * Switch.scale t K μ * ε
  have hr := ensemble_family hm
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (by norm_num) (Switch.scale_nonneg ..)) he.1
  have hq : Switch.ProbLaw q := (Switch.prob_law hm).blend he _
  have hf (z : Site L) (b) : Switch.gains c a {y} z b - Switch.taxes d a {y} z b ≤
      amount t K μ (root q) (edge L z b) - amount t K μ m (edge L z b) := by
    rw [← Switch.score_root hq]
    by_cases hx : z ∈ ({y} : Finset _) ∧ b = a
    · have hn : 0 ≤ Switch.taxes d a {y} z b := mul_nonneg hd
        (sum_nonneg fun _ _ => contact_nonneg ..)
      rw [Switch.gains,ite_eq_left hx]
      exact (sub_le_self _ hn).trans_eq (by rw [mem_singleton.mp hx.1,hx.2])
    rw [Switch.gains,ite_eq_right hx,Switch.taxes,sum_singleton]
    have hl := Switch.contact_loss (Switch.prob_law hm) he ht K μ (edge L y a) (edge L z b)
    unfold q d
    linarith only [hl,amount_le hr ht K μ (edge L z b)]
  have hh := sum_le_sum (s := univ) fun z _ => sum_le_sum (s := univ) fun b _ => hf z b
  simp only [Finset.sum_sub_distrib,Switch.gains_sum,Switch.taxes_sum,amount_sum,card_singleton,Nat.cast_one,
    one_mul] at hh
  have hu := (ground (t,K,μ) L).toField.le_total (root_mem hq)
  simp only [zero_mul,sub_zero] at hu
  change bottom (t,K,μ) L ≤ total t K μ L (root q) at hu
  change c ≤ _
  unfold d at hh
  linarith only [hh,hu]

theorem bare_angle (ht : 0 < t) (hm : m ∈ ensembles (Site L)) (y : Site L) (a : Bool) :
    Switch.dist (Diag.prob m) (edge L y a) - align m (edge L y a) ≤ (total t K μ L m - bottom (t,K,μ) L) / t := by
  apply (le_div_iff₀' ht).mpr
  rw [← Switch.score_eq (ensemble_family hm) t K μ]
  have he := bare_gain (K:=K) (μ:=μ) ht hm (Set.left_mem_Icc.mpr zero_le_one) y a
  have hb (f : Bool ↪ Site L) : Switch.blend 0 (Diag.prob m) f = Diag.prob m := by
    funext σ
    simp [Switch.blend]
  simpa only [hb,mul_zero,add_zero] using he

theorem bare_profit (ht : 0 < t) (hm : m ∈ ensembles (Site L))
    (he : ε ∈ Set.Icc (0:ℝ) 1) (y : Site L) (a : Bool) :
    Switch.profit ε (Diag.prob m) (edge L y a) ≤
      ((total t K μ L m - bottom (t,K,μ) L) + 26 * Switch.scale t K μ * ε) / t := by
  have hf := blend_fee (Switch.prob_law hm) he t K μ (edge L y a) (edge L y a)
  have hh := amount_le (ensemble_family hm) ht K μ (edge L y a)
  have hg := bare_gain (K:=K) (μ:=μ) ht hm he y a
  unfold Switch.score at hg hh
  rw [le_div_iff₀' ht,Switch.profit]
  linarith only [hg,hh,hf]

end XY.Square.Faint
