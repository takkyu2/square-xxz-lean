module

public import XXZ.SunSupply

/-!
# An aligned refining sequence for each fixed finite volume and temperature
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {P : ℕ} [NeZero P] [NeZero B] {b h : ℝ}

def Aligned (t K β : ℝ) (L B P : ℕ) :=
  ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n : ℕ) [NeZero n],
    P ∣ n → Tempo β N n → ∀ p : Layout L N, Sleet.Fits p n B → ∃ G, sparse t K β p G

theorem Aligned.exact_moment (hs : Aligned t K β L B P) (ht : 0 < t) (hk : 2*t < K)
    (hb : 0 < β) (he : Even B) (hc : 8*B ≤ β) (hx : 2*B ∣ L+3) (hh : |h| ≤ 1/(B:ℝ)^3) :
    Crown.moment t K h β L ≤ Crown.moment t K 0 β L * Real.exp (correction β L B) := by
  obtain ⟨T,hT,hd,hl,hu⟩ := time_period hc
  have hz : NeZero T := ⟨hT.ne'⟩
  have hw : Tendsto (fun n : ℕ => T*(P*(n+1))) atTop atTop := by
    refine tendsto_atTop_mono (f:=id) ?_ tendsto_id
    intro n
    have hP := NeZero.pos P
    change n ≤ T*(P*(n+1))
    exact (show n ≤ P*(n+1) by nlinarith).trans (Nat.le_mul_of_pos_left _ hT)
  refine le_of_tendsto ((tiled_limit ..).comp hw) ?_
  filter_upwards [hw.eventually hs] with n hn
  obtain ⟨hroom,hq⟩ := fine_time hd hx hl hu (P*(n+1))
  obtain ⟨p,hp⟩ := hroom.layout
  exact finite_cost ht hk hb he hc hh hp hq (hn _ (dvd_mul_right _ _) hq p hp)

theorem estimate (ht : 0 < t) (hk : 2*t < K) (he : Even B)
    (h : ∀ᶠ L : ℕ in atTop, ∀ β : ℝ, b ≤ β → 0 < β → Aligned t K β L B P) :
    ∃ M : ℕ, Estimate t K (1/(B:ℝ)^3) (1/(2*B)) 2 B M (max b (8*B)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  refine ⟨M,Crown.estimate (NeZero.pos B) (by positivity) (by positivity) (by norm_num) ?_⟩
  intro L hl hx β hb hp y hy
  rw [mul_comm _ (Crown.moment ..)]
  exact (hM L hl β (le_trans (le_max_left _ _) hb) hp).exact_moment
    ht hk hp he (le_trans (le_max_right _ _) hb) hx hy

end XY.Square.Sun
