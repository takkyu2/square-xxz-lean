module

public import XXZ.DriveWindow

/-!
# Maxima of bounded observables on the space of soft vectors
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

def stepSize (n : ℕ) := (1:ℝ)/(n+1)
theorem stepSize_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity
theorem stepSize_zero : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem ground_soft (l : Road (𝒰 : Filter ι) p) :
    UnitSoft l (fun i => vector (l.z i) (l.L i)) := by
  have hu (i) := (ground (l.z i) (l.L i)).1
  exact ⟨⟨⟨1,Eventually.of_forall fun i => (hu i).le⟩,
    tendsto_const_nhds.congr fun i => by rw [cost_eq,hu,mul_one,bottom,sub_self]⟩,Eventually.of_forall hu⟩

def Optimal (l : Road (𝒰 : Filter ι) p) (P : Ops l) (α : Vecs l) :=
  UnitSoft l α ∧ ∀ β, UnitSoft l β → value l P β ≤ value l P α

theorem maximize (h : Bound l P) : ∃ α, Optimal l P α := by
  let S : Set ℝ := {z | ∃ β, UnitSoft l β ∧ value l P β = z}
  have hn : S.Nonempty := ⟨_,_,ground_soft l,rfl⟩
  obtain ⟨b,hb⟩ := h
  have hv : Bound l P := ⟨b,hb⟩
  have hs : BddAbove S := by
    refine ⟨b,?_⟩
    rintro _ ⟨v,hu,rfl⟩
    apply le_of_tendsto (value_limit hv hu.1.small)
    filter_upwards [hu.2,hb] with i hi hj
    exact (Pulse.val_norm ..).trans (by rwa [hi,mul_one])
  let J (i : ι) (n : ℕ) := ∃ v : Wave (Site (l.L i)), mass v = 1 ∧
    Faint.cost (l.z i) v ≤ stepSize n ∧ sSup S - stepSize n ≤ Pulse.val v (P i)
  have hh (n) : ∀ᶠ i in (𝒰 : Filter ι), J i n := by
    obtain ⟨_,⟨v,hu,rfl⟩,ht⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ (stepSize_pos n))
    filter_upwards [hu.2,hu.1.zero.eventually (ge_mem_nhds (stepSize_pos n)),
      (value_limit hv hu.1.small).eventually (le_mem_nhds ht)] with i hi hj hk
    exact ⟨v i,hi,hj,hk⟩
  obtain ⟨N,hN,_,hJ⟩ := diagonalize l.far hh
  choose! v hv' using fun i hi => (show J i (N i) from hi)
  have hu := hJ.mono fun i hi => (hv' i hi).1
  have hz := stepSize_zero.comp hN
  have ht : UnitSoft l v :=
    ⟨⟨⟨1,hu.mono fun _ hi => hi.le⟩,squeeze_zero' (Eventually.of_forall fun _ => cost_nn ..)
      (hJ.mono fun i hi => (hv' i hi).2.1) hz⟩,hu⟩
  refine ⟨v,ht,fun β hβ => (le_csSup hs (show value l P β ∈ S from ⟨_,hβ,rfl⟩)).trans ?_⟩
  have he := hz.const_sub (sSup S)
  rw [sub_zero] at he
  exact le_of_tendsto_of_tendsto he (value_limit hv ht.1.small)
    (hJ.mono fun i hi => (hv' i hi).2.2)

end XY.Square.Drive
