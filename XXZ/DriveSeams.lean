module

public import XXZ.DriveLocale

/-!
# Removing the seam in the spatial mean of a noninvariant state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

variable {ω η : State}

def drift (x : Cell) (ω : State) : State := fun w => ω (relabel (x + ·) w)
def spatial (ω : State) (n : ℕ) : State := block n fun i => drift (liftSite n i) ω

theorem shifted_error (hw : Local ω) (f : X ↪ Cell) (w : Word X) (n : ℕ) :
    ‖Selection.image (pull (liftSite n) ω) (relabel f w) - spatial ω n (relabel f w)‖ ≤
      ∑ x, block n (seamCost n (f x)) := by
  rw [image_word,spatial,block_apply,block_sum (fun z i => seamCost n (f i) z)]
  have hh (g g' : Site n → ℂ) : block n g - block n g' = block n (fun z => g z - g' z) := by
    simp only [block,smul_sub,sum_sub_distrib]
  rw [hh]
  refine (norm_block n _).trans (block_le n ?_)
  intro z
  by_cases he : ∀ i, liftSite n (z+project n (f i)) = liftSite n z+f i
  · simp only [pull_apply,relabel_comp,drift,Function.comp_def,shiftMap,he,sub_self,norm_zero]
    exact sum_nonneg fun i _ => seamCost_nonneg _ _ _
  push Not at he
  obtain ⟨i,hi⟩ := he
  refine (norm_sub_le ..).trans ((add_le_add (hw.bound _) (hw.bound _)).trans ?_)
  refine le_trans ?_ (single_le_sum (f:=fun j => seamCost n (f j) z)
    (fun j _ => seamCost_nonneg _ _ _) (mem_univ i))
  norm_num [seamCost,hi]

theorem spatial_limit {v : ℕ → ℕ} (hv : StrictMono v) (hw : Local ω)
    (h : Tendsto (fun i => Selection.image (pull (liftSite (v i)) ω)) atTop (𝓝 η)) :
    Tendsto (spatial ω ∘ v) atTop (𝓝 η) := by
  apply tendsto_pi_nhds.mpr
  intro w
  obtain ⟨u,hu⟩ := local_word (F:=sites w) (w:=w) (Subset.refl _)
  let f := inPatch (sites w)
  have hz : Tendsto (fun n => ∑ i, block n (seamCost n (f i))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun i _ => seamCost_limit (f i))
  have ht := squeeze_zero_norm (shifted_error hw f u) hz
  have he := (tendsto_pi_nhds.mp h w).sub (ht.comp hv.tendsto_atTop)
  simpa only [Function.comp_apply,show relabel f u = w from hu,sub_sub_cancel,sub_zero] using he

end XY.Square.Drive
