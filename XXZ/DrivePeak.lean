module

public import XXZ.DriveClock

/-!
# Peak trials at arbitrary rates and fixed phases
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

theorem peak_lower (ht : 0 < p.1) (hu : UnitSoft l α) {g : ι → ℝ} (hg : Tendsto g 𝒰 (𝓝 0))
    (h : ∀ᶠ i in (𝒰 : Filter ι), magnetization p - g i ≤ Pulse.val (α i) (W 0)) :
    value l (wField l) α = magnetization p := by
  have he := hg.const_sub (magnetization p)
  rw [sub_zero] at he
  exact le_antisymm (value_w_cap ht hu)
    (le_of_tendsto_of_tendsto he (value_limit (w_bound l) hu.1.small) h)

theorem peak_soft (l : Road (𝒰 : Filter ι) p) (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2) :
    ∃ α, UnitSoft l α ∧ value l (wField l) α = magnetization p := by
  let q : Net 𝒰 p := ⟨l.L,l.z,l.far,l.close,l.zone⟩
  have he (n) : ∀ᶠ i in (𝒰 : Filter ι), ∃ u : Wave (Site (l.L i)), mass u = 1 ∧
      Faint.cost (l.z i) u < stepSize n ∧ magnetization p - stepSize n < Pulse.val u (W 0) :=
    (q.attain ht ha (stepSize_pos n) (fun _ (_ : Fin 1) => 0)).mono fun _ hi => of_hit hi
  obtain ⟨N,hN,_,hj⟩ := diagonalize l.far he
  choose! v hv using fun i (h : ∃ u : Wave (Site (l.L i)), mass u = 1 ∧
      Faint.cost (l.z i) u < stepSize (N i) ∧ magnetization p - stepSize (N i) < Pulse.val u (W 0)) => h
  have hu := hj.mono fun i hi => (hv i hi).1
  have hz := stepSize_zero.comp hN
  have hh : UnitSoft l v := ⟨⟨⟨1,hu.mono fun _ hi => hi.le⟩,
    squeeze_zero' (Eventually.of_forall fun _ => cost_nn ..)
      (hj.mono fun i hi => (hv i hi).2.1.le) hz⟩,hu⟩
  exact ⟨v,hh,peak_lower ht hh hz (hj.mono fun i hi => (hv i hi).2.2.le)⟩

theorem clear_peak (ht : 0 < p.1) (hp : Suitable p) (h : peakTrial d α) : Clear d α := by
  have hs : score l 0 1 0 = wField l := by funext i; simp [score,wField]
  have he : Optimal l (score l 0 1 0) α := by
    rw [hs]
    refine ⟨⟨trial_soft h.1,h.1.unit⟩,fun β hb => ?_⟩
    exact (value_w_cap ht hb).trans_eq
      (tendsto_nhds_unique h.2 (value_limit (w_bound l) h.1.flat.small))
  exact he.clear zero_lt_one ht hp h.1 h

theorem as_peak (hu : Trial d α) (he : value l (wField l) α = magnetization p) :
    peakTrial d α := by
  rw [peakTrial,← he]
  exact ⟨hu,value_limit (w_bound l) hu.flat.small⟩

end XY.Square.Drive
