module

public import XXZ.PinQuote

/-!
# An ordered volume limit followed by a vanishing local source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {ι : Type*} {U : Ultrafilter ι} {g : ι → ℝ → ℝ} {R : ℝ × ι → ℝ}

def stages (U : Ultrafilter ι) := (𝓝[>] (0:ℝ)).curry (U : Filter ι)

instance (U : Ultrafilter ι) : (stages U).NeBot := by
  rw [neBot_iff]
  intro h
  have hh : ∀ᶠ _i in stages U, False := by rw [h]; simp
  rw [stages,eventually_curry_iff] at hh
  exact hh.exists.choose_spec.exists.choose_spec

theorem stage_small (U : Ultrafilter ι) : Tendsto Prod.fst (stages U) (𝓝[>] 0) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro S hs
  rw [stages,eventually_curry_iff]
  exact (eventually_mem_set.mpr hs).mono fun x hx => Eventually.of_forall fun _ => hx

theorem stage_late (U : Ultrafilter ι) : Tendsto Prod.snd (stages U) U :=
  Tendsto.curry (f:=fun (_ : ℝ) (i : ι) => i) (Eventually.of_forall fun _ => tendsto_id)

def levels (U : Ultrafilter ι) (g : ι → ℝ → ℝ) :=
  {b : ℝ | ∃ s : ℝ, 0 < s ∧ ∀ᶠ i in (U : Filter ι), g i s ≤ b}

def slope (U : Ultrafilter ι) (g : ι → ℝ → ℝ) := sInf (levels U g)

def Ordered (U : Ultrafilter ι) (g : ι → ℝ → ℝ) (a : ℝ) :=
  ∀ᶠ i in (U : Filter ι), (∀ s, 0 < s → g i s ∈ Set.Icc 0 a) ∧ MonotoneOn (g i) (Set.Ioi 0)

theorem Ordered.high (h : Ordered U g a) : a ∈ levels U g :=
  ⟨1,zero_lt_one,h.mono fun _ hi => (hi.1 1 zero_lt_one).2⟩

theorem Ordered.low (h : Ordered U g a) : 0 ∈ lowerBounds (levels U g) := by
  rintro b ⟨s,hs,hb⟩
  obtain ⟨i,hi,he⟩ := (h.and hb).exists
  exact (hi.1 _ hs).1.trans he

theorem Ordered.le (h : Ordered U g a) (hb : b ∈ levels U g) : slope U g ≤ b :=
  csInf_le ⟨0,h.low⟩ hb

theorem Ordered.bounds (h : Ordered U g a) : slope U g ∈ Set.Icc 0 a :=
  ⟨le_csInf ⟨_,h.high⟩ h.low,h.le h.high⟩

theorem Ordered.above (h : Ordered U g a) (hb : b < slope U g) (hs : 0 < s) :
    ∀ᶠ i in (U : Filter ι), b < g i s := by
  apply Ultrafilter.frequently_iff_eventually.mp
  exact fun hh => hb.not_ge (h.le ⟨s,hs,hh.mono fun _ hi => le_of_not_gt hi⟩)

theorem Ordered.below (h : Ordered U g a) (hb : slope U g < b) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ i in (U : Filter ι), g i s < b := by
  obtain ⟨c,⟨s,hs,hc⟩,hl⟩ := exists_lt_of_csInf_lt (show (levels U g).Nonempty from ⟨_,h.high⟩) hb
  exact ⟨s,hs,hc.mono fun _ hi => lt_of_le_of_lt hi hl⟩

end XY.Square.Pin
