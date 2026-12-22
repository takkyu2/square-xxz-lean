module

public import XXZ.RidgeFinite

/-!
# Deducing a width bound from arbitrarily fine compatible meshes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ridge

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Sun

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {r : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {h : ℝ} [NeZero B]

def Bound (t K β a : ℝ) (L B : ℕ) :=
  ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, ∃ n : ℕ, ∃ _ : NeZero n,
    Tempo β N n ∧ ∃ p : Layout L N, Sleet.Fits p n B ∧ Works t K β a p

theorem fixed (hs : Bound t K β a L B) (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (hh : |h| ≤ a) :
    Crown.moment t K h β L ≤ Crown.moment t K 0 β L * Real.exp (correction β L B) := by
  refine le_of_tendsto_of_tendsto_of_frequently (tiled_limit ..) tendsto_const_nhds ?_
  refine hs.mono ?_
  rintro N ⟨_,n,_,hT,p,hp,h⟩
  exact finite ht hk hb hp hT hh h


def Cold (t K a : ℝ) (B : ℕ) :=
  ∀ᶠ L : ℕ in atTop, 2*B ∣ L+3 → ∃ᶠ β : ℝ in atTop, Bound t K β a L B

theorem Cold.gap (hs : ∃ᶠ β : ℝ in atTop, Bound t K β a L B)
    (ht : 0 < t) (hk : 2*t < K) (ha : 0 < a) : ChargeGap t K L a := by
  apply (gap_iff t K L ha.le).mpr
  intro h hh
  refine le_antisymm ?_ (box_center_lower ..)
  have hp := ((fixed_side t K (2*K+h) L).sub (fixed_side t K (2*K) L)).sub_const (h/2)
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id (α:=ℝ)).atTop_mul_const (by positivity : 0 < 1/(2*B:ℝ)))
  have hf : ∃ᶠ β : ℝ in atTop, excess t K h β L ≤ 2*Real.exp (-(β*(1/(2*B)))) := by
    refine (hs.and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro β ⟨hs,hβ⟩
    apply (moment_iff _ _ _ _ hβ _).mpr
    rw [mul_comm _ (Crown.moment ..)]
    exact fixed hs ht hk hβ hh
  have hq := le_of_tendsto_of_tendsto_of_frequently hp (he.const_mul 2) hf
  linarith

theorem Cold.width (h : Cold t K a B) (ht : 0 < t) (hk : 2*t < K) (ha : 0 < a) :
    a ≤ XY.Square.width t K := by
  apply width_of_gaps ha.le
  exact ((Crown.sample 0 B (NeZero.pos _)).and_eventually h).mono
    fun _ hL => Cold.gap (hL.2 hL.1.2) ht hk ha

end XY.Square.Ridge
