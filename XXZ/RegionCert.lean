module

public import XXZ.RegionMesh

/-!
# An exact thermal moment estimate from the sparse region criterion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {n B : ℕ} [NeZero B] {h : ℝ}

def Regular (t K β : ℝ) (L B : ℕ) :=
  ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n : ℕ) [NeZero n],
    Tempo β N n → ∀ p : Layout L N, Fits p n B → ∃ G, sparse t K β p G

def correction (β : ℝ) (L B : ℕ) := β*volume L * (2*Real.exp (-(β*(1/(2*B)))))

theorem finite_cost [NeZero n] (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (he : Even B)
    (hc : 8*B ≤ β) (hh : |h| ≤ 1/(B:ℝ)^3) (hp : Fits p n B) (hr : Tempo β N n)
    (hs : ∃ G, sparse t K β p G) :
    Crown.tiled t K h β L N ≤ Crown.moment t K 0 β L * Real.exp (correction β L B) := by
  obtain ⟨G,hg⟩ := hs
  refine (laplace ht hk hb hp hr he (many hp hr hc) hh hg).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Crown.moment_pos ..).le)
  have hh' := slices hp hr
  have hu := size_cost hp hr
  unfold correction
  exact mul_le_mul hu (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hh'))
    (by norm_num)) (by positivity) ((Nat.cast_nonneg _).trans hu)

theorem Regular.exact_moment (hs : Regular t K β L B) (ht : 0 < t) (hk : 2*t < K)
    (hb : 0 < β) (he : Even B) (hc : 8*B ≤ β) (hx : 2*B ∣ L+3) (hh : |h| ≤ 1/(B:ℝ)^3) :
    Crown.moment t K h β L ≤ Crown.moment t K 0 β L * Real.exp (correction β L B) := by
  obtain ⟨T,hT,hd,hl,hu⟩ := time_period hc
  have hz : NeZero T := ⟨hT.ne'⟩
  have hw : Tendsto (fun n : ℕ => T*(n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ T*(n+1) by nlinarith) tendsto_id
  refine le_of_tendsto ((tiled_limit ..).comp hw) ?_
  filter_upwards [hw.eventually hs] with n hn
  obtain ⟨hroom,hq⟩ := fine_time hd hx hl hu (n+1)
  obtain ⟨p,hp⟩ := hroom.layout
  exact finite_cost ht hk hb he hc hh hp hq (hn _ hq p hp)

end XY.Square.Region
