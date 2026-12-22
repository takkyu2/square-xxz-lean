module

public import XXZ.SunAlign

/-!
# A nonzero interval at every point of the open easy axis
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

variable {m : ℝ}

theorem complete (h : Cusp.Base t K m) (hk : 2*t < K) :
    ∃ (a c C : ℝ) (R M : ℕ) (b : ℝ), 0 < b ∧ Estimate t K a c C R M b := by
  have ht := h.pos
  obtain ⟨e,c,B,_,he,hm,hc,hB,hE,hready⟩ := Dawn.prepare h hk (a:=20000) (by norm_num)
  obtain ⟨g,Q,_,_,hs⟩ := Gale.settings K (8*20000) B
  obtain ⟨j,hl⟩ := (large K B (Harbor.chance_pos (Gale.power_pos hk g Q)
    (totalWishes B g))).exists
  obtain ⟨b,hb,hh⟩ := hready.handles ht hk hc (2*j)
  have heven : Even (scale B (2*j)) := hE.mul_left _
  suffices ∃ M : ℕ, Estimate t K (1/(scale B (2*j):ℝ)^3)
      (1/(2*scale B (2*j))) 2 (scale B (2*j)) M (max b (8*scale B (2*j))) by
    obtain ⟨M,hM⟩ := this
    exact ⟨_,_,_,_,M,_,hb.trans_le (le_max_left ..),hM⟩
  apply estimate ht hk heven (P:=g*Q)
  filter_upwards [hh] with L hL
  intro β hb' hp
  filter_upwards [hL β hb',Crown.fine_limit t K β L,
    mesh_small (Gale.room_pos g Q) β (budget t K β L + demand*(β*volume L))] with N hN hf hg
  intro _ n hn hq hh p hr
  obtain ⟨H,heq⟩ := hq
  have hH : NeZero H := ⟨by intro h0; simp [h0] at heq; exact hn.out heq⟩
  exact supply ht hk hp he hm hB hs hl hf (hN _ hh) hh hr heq hg

end XY.Square.Sun
