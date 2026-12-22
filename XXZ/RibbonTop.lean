module

public import XXZ.RibbonSample

/-!
# The exact maximum over the full Hilbert space inherits a holomorphic extension
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ribbon

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {S : Set ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

theorem top_cont (A B : Op X) : Continuous (top A B) := by
  have hh : Continuous (exp : Op X → Op X) := (show Differentiable ℂ (exp : Op X → Op X) from
    fun z => (exp_analytic _).differentiableAt).continuous
  exact ((hh.comp (show Continuous (fun x : ℝ => beam A B x) by unfold beam; fun_prop)).norm).log
    fun x => norm_ne_zero_iff.mpr (Matrix.isUnit_exp _).ne_zero

theorem Lane.lift (hs : IsOpen S) (hc : IsSimplyConnected S) (hf : ∀ z ∈ S, conj z ∈ S)
    (h : Lane S A B) : Ribbon.Lift S (top A B) := by
  have hh (ε : ℝ) : ∃ G : ℂ → ℂ, 0 < ε → DifferentiableOn ℂ G S ∧
      (∀ z ∈ S, ‖G z‖ ≤ Real.exp (2*(top A B z.re + ε))) ∧
      ∀ x : ℝ, (x:ℂ) ∈ S → ∃ v : ℝ, G x = (v:ℂ) ∧
        v ∈ Set.Icc (Real.exp (2*(top A B x - ε))) (Real.exp (2*(top A B x + ε))) := by
    by_cases he : 0 < ε
    · exact ⟨_,fun _ => (sample hs hc hf h he).choose_spec⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose G hG using hh
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg (x : ℝ) : Tendsto (fun ε : ℝ => Real.exp (2*(top A B x+ε))) (𝓝[>] 0)
      (𝓝 (Real.exp (2*top A B x))) := by
    simpa using ((ht.const_add (top A B x)).const_mul 2).rexp
  have hb := top_cont A B
  refine lift_limit (A:=G) hs (hp.mono fun ε he => (hG ε he).1)
    (B:=fun x => Real.exp (2*(top A B x+1))) (by fun_prop) ?_ ?_ ?_
  · filter_upwards [hp,ht.eventually (gt_mem_nhds zero_lt_one)] with ε he hu z hz
    have hu : ε < 1 := hu
    exact ((hG ε he).2.1 z hz).trans (Real.exp_le_exp.mpr (by linarith))
  · intro x hx
    have hv : Tendsto (fun ε : ℝ => Real.exp (2*(top A B x-ε))) (𝓝[>] 0)
        (𝓝 (Real.exp (2*top A B x))) := by
      simpa using ((ht.const_sub (top A B x)).const_mul 2).rexp
    have hm : ∀ᶠ ε in 𝓝[>] (0:ℝ), ((G ε x).re:ℂ) = G ε x ∧
        (G ε x).re ∈ Set.Icc (Real.exp (2*(top A B x - ε))) (Real.exp (2*(top A B x + ε))) := by
      filter_upwards [hp] with ε hε
      obtain ⟨v,hv,hu⟩ := (hG ε hε).2.2 x hx
      simp only [hv,Complex.ofReal_re,true_and]
      exact hu
    have hn := tendsto_of_tendsto_of_tendsto_of_le_of_le' hv (hg x)
      (hm.mono fun _ hh => hh.2.1) (hm.mono fun _ hh => hh.2.2)
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hn).congr' (hm.mono fun _ hh => hh.1)
  intro z hz b h
  filter_upwards [hp,(hg z.re).eventually (gt_mem_nhds h)] with ε hε he
  exact ((hG ε hε).2.1 z hz).trans (le_of_lt he)

end XY.Square.Ribbon
