module

public import XXZ.AxisWalk

/-!
# Coset-corrected restrictions recover a specified periodic state inside the mean
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Switch

open Finset EasyAxis

variable {L : ℕ} {t K s ε : ℝ} {ω η : State} {X : Type} [Fintype X] {m : Table X}
  {p : Config X → ℝ} {f g : Bool ↪ X}

open CellOrder
def part (ω : State) (L : ℕ) (z : Site L) (j : Site 1) :=
  pull (Equiv.addLeft z).toEmbedding (pull (liftSite L)
    (slide plane ω (liftSite 1 j - liftSite L z)))

def tag (ω : State) (L : ℕ) (j : Site 1) := block L fun z => part ω L z j

def tagged (ω : State) (L : ℕ) : State := fun w => tag ω L 0 (relabel (project L) w)

theorem tag_mem (h : Local ω) (L : ℕ) (j : Site 1) :
    tag ω L j ∈ ensembles (Site L) := by
  refine block_mem convex_closedConvexHull _ _ fun z => pull_ensemble ?_ _
  exact (h.valid.restrict ⟨_,plane.inj _⟩) _ _

theorem tag_mean (h : Repeats 1 ω) (L : ℕ) :
    block 1 (tag ω L) = sampleBox (cellMean 1 ω) L := by
  unfold tag sampleBox
  rw [Pulse.Axis.exchange]
  apply congrArg (block L)
  funext z u
  simp only [part,block_apply,pull_apply,slide,mean_word]
  let v := relabel (liftSite L) (relabel (Equiv.addLeft z).toEmbedding u)
  change block 1 (fun j => atPos ω v (liftSite 1 j - liftSite L z)) =
    block 1 (fun j => atPos ω v (liftSite 1 j))
  rw [← Pulse.Axis.block_translate (fun j => atPos ω v (liftSite 1 j)) (project 1 (-liftSite L z))]
  exact congrArg (block 1) (funext (fun j => period h v
    (by rw [sub_eq_add_neg,project_add,lifted,lifted])))

theorem tag_error (h : Repeats 1 ω) (f : X ↪ Cell)
    (hi : Function.Injective (project L ∘ f)) (w : Word X) :
    ‖tagged ω L (relabel f w) - ω (relabel f w)‖ ≤ ∑ i, block L (seamCost L (f i)) := by
  have hbox : tagged ω L (relabel f w) =
      block L (fun z => slide plane ω (0-liftSite L z) (relabel (frameAt L f hi z) w)) := by
    simp only [tagged,tag,part,show liftSite 1 0 = 0 from by simp [liftSite],block_apply,pull_apply,relabel_comp]
    rfl
  rw [hbox,block_sum (fun z i => seamCost L (f i) z)]
  have eq : ∀ (g : Site L → ℂ) (a : ℂ), block L g - a = block L (fun z => g z - a) := by
    intro g a
    conv => lhs; rhs; rw [← block_const L a]
    simp only [block,smul_sub,Finset.sum_sub_distrib]
  rw [eq]
  refine (norm_block L _).trans (block_le L ?_)
  intro z
  by_cases he : ∀ i, liftSite L (z + project L (f i)) = liftSite L z + f i
  · have hf : ⇑(frameAt L f hi z) = (liftSite L z + ·) ∘ f := funext he
    rw [hf,← relabel_comp]
    have hx (v : Word Cell) : slide plane ω (0 - liftSite L z) (relabel (liftSite L z + ·) v) = ω v := by
      change ω (plane.word (0 - liftSite L z) (plane.word (liftSite L z) v)) = ω v
      rw [plane.comp,sub_add_cancel]
      simp [Shifts.word,plane,relabel]
    rw [hx,sub_self,norm_zero]
    exact Finset.sum_nonneg fun i _ => seamCost_nonneg _ _ _
  push Not at he
  obtain ⟨i,hi'⟩ := he
  refine (norm_sub_le _ _).trans ((add_le_add (h.1.bound _) (h.1.bound _)).trans ?_)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => seamCost L (f j) z)
    (fun j _ => seamCost_nonneg _ _ _) (Finset.mem_univ i))
  norm_num [seamCost,hi']

theorem tagged_limit (h : Repeats 1 ω) : Tendsto (tagged ω) atTop (𝓝 ω) := by
  apply tendsto_pi_nhds.mpr
  intro w
  obtain ⟨v,hv⟩ := local_word (F := sites w) (w := w) (Finset.Subset.refl _)
  let f := inPatch (sites w)
  have hz : Tendsto (fun L => ∑ i, block L (seamCost L (f i))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => seamCost_limit (f i))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((project_eventually_injective f).mono fun _ hi => by
      have he := tag_error h f hi v
      rw [show relabel f v = w from hv] at he
      exact he) hz)

end XY.Square.Switch
