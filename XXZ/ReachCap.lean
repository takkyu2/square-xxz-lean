module

public import XXZ.ReachGain

/-!
# Closed finite tests and stability under local convergence with slack
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reach

open Finset Matrix Selection Pulse.Iso Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {p z : Parameters} {ω η : State} {x y : Cell}

def gate (δ C : ℝ) (m : ℕ) : Set State :=
  {ω | 8*δ ≤ (amplitude ω).re ∧ Cap C m ω}

theorem closed_gate (δ C : ℝ) (m : ℕ) : IsClosed (gate δ C m) := by
  change IsClosed ({ω : State | 8*δ ≤ (amplitude ω).re} ∩ {ω | Cap C m ω})
  apply IsClosed.inter (isClosed_le continuous_const (Complex.continuous_re.comp continuous_amplitude))
  unfold Cap
  simp only [Set.ofPred_forall]
  repeat' apply isClosed_iInter; intro _
  exact isClosed_le (continuous_W _) continuous_const

theorem width_mono (hj : 0 < j) (h : a ≤ b) : width a j ≤ width b j :=
  div_le_div_of_nonneg_right h (by positivity)

theorem finite_limit {X : Type} {l : Filter X} {v : X → State}
    (hl : Tendsto v l (𝓝 ω)) (hc : Cap a m ω) (hab : a < b) :
    ∀ᶠ i in l, Cap b m (v i) := by
  have hi : ∀ᶠ i in l, ∀ j ∈ Set.Iic m, ∀ x ∈ {x : Cell | span x < m},
      0 < j → 2^j ≤ span x → (spatialW (v i) x).re ≤ width b j := by
    refine (eventually_all_finite (Set.finite_Iic m)).mpr fun j _ =>
      (eventually_all_finite (finite_span m)).mpr fun x hx => ?_
    by_cases he : 0 < j ∧ 2^j ≤ span x
    · have hh : (spatialW ω x).re < width b j :=
        (hc j he.1 x he.2 hx).trans_lt (div_lt_div_of_pos_right hab (by have := he.1; positivity))
      filter_upwards [(((continuous_W x).tendsto _).comp hl).eventually (gt_mem_nhds hh)] with i hi
      exact fun _ _ => le_of_lt hi
    exact Eventually.of_forall fun i hj hh => (he ⟨hj,hh⟩).elim
  filter_upwards [hi] with i h
  intro j hj x hx hm
  have := Tile.binary j
  exact h j (Set.mem_Iic.mpr (by omega)) x hm hj hx

theorem slack {X : Type} {l : Filter X} {v : X → State}
    (hl : Tendsto v l (𝓝 ω)) (hc : ω ∈ gate (2*δ) (C/2) m) (hd : 0 < δ) (hp : 0 < C) :
    ∀ᶠ i in l, v i ∈ gate δ C m := by
  have he : 8*δ < (amplitude ω).re := by linarith [hc.1]
  filter_upwards [(Complex.continuous_re.continuousAt.tendsto.comp
    (continuous_amplitude.continuousAt.tendsto.comp hl)).eventually (lt_mem_nhds he),
    finite_limit hl hc.2 (half_lt_self hp)] with i hi hq
  exact ⟨le_of_lt hi,hq⟩

theorem close_tail (hc : 0 ≤ C) (hs : Cap C (2^n) ω)
    (hl : ∀ j : ℕ, n ≤ j → ∀ x : Cell, 2^j ≤ span x → span x < m →
      (spatialW ω x).re ≤ width C j) : Cap C m ω := by
  intro j hj x hx hm
  by_cases he : n ≤ j
  · exact hl j he x hx hm
  rcases lt_or_ge (span x) (2^n) with hu|hu
  · exact hs j hj x hx hu
  exact (hl n le_rfl x hu hm).trans (width_anti hc hj (by omega))

end XY.Square.Reach
