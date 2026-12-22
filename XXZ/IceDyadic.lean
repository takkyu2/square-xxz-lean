module

public import XXZ.IceStep

/-!
# Uniform choice of labels at all sufficiently large dyadic scales
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

variable {κ m e : ℝ}

def regular (t κ m e δ c : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ K, Cusp.Band t κ δ K →
    1 ≤ (K-2*t)*((2^k:ℕ):ℝ)^2 → Calm t K m e c (2^k)

theorem dyadic (h : Cusp.Base t κ m) (hp : Precision m e) (he : 2*e < m) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ regular t κ m e δ c := by
  obtain ⟨i,hi⟩ := eventually_atTop.1 (scope h hp he)
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (i+3) (by norm_num : (1:ℕ)<2)
  let R := 2^d-3
  have hr : R+3 = 2^d := by unfold R; omega
  obtain ⟨δ,c,hδ,hu,hc,ht⟩ := hi R (by omega)
  obtain ⟨j,hj⟩ := eventually_atTop.1 ht
  refine ⟨δ,c,hδ,hu,hc,?_⟩
  filter_upwards [eventually_ge_atTop (j+d)] with k hk
  have ha : side R (k-d) = 2^k := by
    rw [side,hr,← pow_add,Nat.sub_add_cancel (by omega)]
  simpa only [ha] using hj (k-d) (by omega)

theorem abundant (h : Cusp.Base t κ m) :
    ∃ e δ c : ℝ, 0 < e ∧ 100*e < m ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ regular t κ m e δ c := by
  have hm := h.low
  let e := min (m/200) (m^2/16)
  have he : 0 < e := by unfold e; positivity
  have hl : e ≤ m/200 := min_le_left ..
  have hu : e ≤ m^2/16 := min_le_right ..
  have hp : Precision m e := by
    refine ⟨he,by linarith,?_⟩
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ m/2) (show m/2 ≤ m-e by linarith)]
  obtain ⟨δ,c,hδ,hc,ha,hr⟩ := dyadic h hp (by linarith)
  exact ⟨e,δ,c,he,by linarith,hδ,hc,ha,hr⟩

end XY.Square.Ice
