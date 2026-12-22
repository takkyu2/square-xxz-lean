module

public import XXZ.AxisRates

/-!
# A vanishing intensive budget for unrestricted torus trials after the change of basis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.EasyAxis

open Finset CellOrder Neel Switch

variable {L : ℕ} {t K r s ε : ℝ} {ω η : State} {x y : Cell} {X : Type} [Fintype X]

theorem cont_value (t K s : ℝ) : Continuous (value t K s) := by
  have := continuous_densityEnergy t K (2*K)
  unfold value double
  fun_prop

theorem exists_peak (t K s : ℝ) (L : ℕ) : ∃ ψ : Wave (Site L), mass ψ = 1 ∧
    ∀ φ, mass φ = 1 → value t K s (averaged L φ) ≤ value t K s (averaged L ψ) := by
  have hc : Continuous (averaged L) := by
    apply continuous_pi
    intro w
    simp only [averaged_eq,pureMoments]
    exact continuous_const.mul (continuous_finsetSum _ (fun _ _ => continuous_ev _))
  obtain ⟨ψ,hψ,h⟩ := (unit_compact (Site L)).exists_isMaxOn (unit_nonempty _)
    ((cont_value t K s).comp hc).continuousOn
  exact ⟨ψ,hψ,fun _ hφ => h hφ⟩

theorem Best.allowance (h : Best t K s ω) :
    ∃ C : ℕ → ℝ, (∀ L, 0 ≤ C L) ∧ Tendsto C atTop (𝓝 0) ∧
    ∀ L, ∀ ψ : Wave (Site L), mass ψ = 1 →
      value t K s (averaged L ψ) - value t K s (approx ω L) ≤ C L := by
  choose ψ hψ hm using exists_peak t K s
  let C := fun i => max (value t K s (averaged i (ψ i)) - value t K s (approx ω i)) 0
  refine ⟨C,fun _ => le_max_right _ _,?_,fun i _ hu =>
    (sub_le_sub (hm i _ hu) le_rfl).trans (le_max_left _ _)⟩
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨η,_,g,hg,hη⟩ := bounded_compact.tendsto_subseq
    (x := fun i => averaged (f i) (ψ (f i))) (fun _ => averaged_bound (hψ _))
  have hh := hf.comp hg.tendsto_atTop
  have hi : TI η := averaged_limit hh (fun _ => hψ _) hη
  have hv := (cont_value t K s).continuousAt.tendsto.comp hη
  have hu := (cont_value t K s).continuousAt.tendsto.comp ((approx_limit h.1).comp hh)
  have hl := (hv.sub hu).max (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_eq_right (sub_nonpos.mpr (h.2 η hi))] at hl
  exact ⟨g,hl⟩

def extra (m : Table X) (f : Bool ↪ X) := double m (f false) (f true)
def credit (t K s : ℝ) (m : Table X) (f : Bool ↪ X) :=
   amount t K (2*K) m f + 2*s*extra m f

theorem sample_credit (t K s : ℝ) (ω : State) (L : ℕ) :
    (∑ x, ∑ a, credit t K s (sampleBox ω L) (edge L x a)) = volume L * value t K s (approx ω L) := by
  have hd (x : Site L) (a : Bool) : extra (sampleBox ω L) (edge L x a) = double (approx ω L) 0 (step a) := by
    have he := (uniform ω L).shift x [(0,false),(project L (step a),false)]
    simpa [double,extra,approx,edge,pairEmb] using congrArg Complex.re he
  simp only [credit,sum_add_distrib,amount_sum,hd,sample_total,value,sum_const,card_univ,
    nsmul_eq_mul,volume,← mul_sum]
  ring

theorem pure_credit (t K s : ℝ) (ψ : Wave (Site L)) :
    (∑ x, ∑ a, credit t K s (pureMoments ψ) (edge L x a)) =
    volume L * value t K s (averaged L ψ) := by
  have hd (a : Bool) : double (averaged L ψ) 0 (step a) =
      (∑ x, extra (pureMoments ψ) (edge L x a)) / volume L := by
    simp only [double,averaged_eq,relabel_cons,relabel_nil,shiftMap,project_zero,add_zero,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.re_sum, div_eq_inv_mul,extra,edge,pairEmb,Function.Embedding.coeFn_mk,
      ite_true,Bool.false_eq_true,ite_false]
  simp only [credit,sum_add_distrib,amount_sum,total_pure,value,averaged_energy,hd,← sum_div,← mul_sum]
  rw [sum_comm (s := univ (α := Bool))]
  have hv := volume_pos L
  field_simp

end XY.Square.EasyAxis
