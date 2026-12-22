module

public import XXZ.KeelRange

/-!
# Assembling the uniform estimates with fixed positive coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Keel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

theorem combine (h : gets m e a y d k l)
    (he : 0 < e) (hu : e ≤ 1) (hd : 0 < d)
    (h₁ : 2*l ≤ k) (h₂ : k ≤ 4*l) (hh : High e k l) :
    Hull.localRange m e a (effort e) y (Board.unit+1) d k := by
  filter_upwards [h] with L hl
  filter_upwards [hl,eventually_ge_atTop (((2^k:ℕ):ℝ)^3),eventually_gt_atTop 0]
    with β hb ht hp
  obtain ⟨g,hg,hn⟩ := hb
  refine ⟨g,hg,?_⟩
  filter_upwards [hn,Quay.prepare L k hd hp he] with N hn ht'
  intro _ M hk hB hR heq hm hx hβ hs hu' hw
  have ha := hn M hk hB hR heq hm hx hβ hs hu' hw
  subst m e d β k
  obtain ⟨p,hp,⟨t⟩⟩ := internal (M:=M) (l:=l) (by omega)
  obtain ⟨F,hf,hy,hv⟩ := ha p hp t
  have hr : M.R = M.B^4 := by rw [hB,hR]
  exact stock (by unfold Board.unit; norm_num) hp t hr hw he hu
    (by omega) h₁ h₂ hh (fit_band ht' he hu hh (by rwa [hB]) hu') hf hy hv

theorem offers (he : 0 < e) (hu : e ≤ 1) (h : deals m e) : Hull.offers m e := by
  obtain ⟨a,y,ha,hy,hp⟩ := h
  obtain ⟨l₀,hl⟩ := eventually_atTop.mp (Quay.high he)
  refine ⟨a,effort e,y,Board.unit+1,ha,effort_pos he,hy,le_rfl,?_⟩
  filter_upwards [hp,eventually_ge_atTop (4*l₀)] with k hk hh
  obtain ⟨l,h₁,h₂,h⟩ := hk
  exact fun d hd => combine (h d hd) he hu hd.1 h₁ h₂ (hl l (by omega) k h₂)

end XY.Square.Keel
