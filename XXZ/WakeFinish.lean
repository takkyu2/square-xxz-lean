module

public import XXZ.WakeMatch

/-!
# Reduction to a fixed microscopic size
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Wake

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {i j h₀ : ℕ}

theorem raise (h : base m e y d k l) (he : 0 < e) (hu : e ≤ 1)
    (hd : 0 < d) (hb : big l e) (hr : depth l i ≤ k) (hk : scaleRate k ≤ rank i) :
    Keel.gets m e (1/2) y d k (depth l i) := by
  filter_upwards [h] with L hl
  filter_upwards [hl,eventually_ge_atTop (((2^k:ℕ):ℝ)^3),eventually_gt_atTop 0]
    with β hv ht hp
  obtain ⟨g,hg,hn⟩ := hv
  refine ⟨g,hg,?_⟩
  filter_upwards [hn,prepare L i (2^k) hd hp he] with N hn hs
  intro _ M h₁ h₂ h₃ h₄ h₅ h₆ h₇ hg' hm hw
  have hh := hn M h₁ h₂ h₃ h₄ h₅ h₆ h₇ hg' hm hw
  subst k m e d β
  have hr' : M.B ≤ M.R := by
    rw [h₃,← h₂]
    exact le_self_pow₀ M.scene.pos (by decide)
  rw [← h₂] at ht hs
  exact match_pass ⟨he,hu,hb,hw.mono hr',ht,hm,hs,hh⟩ hr hk

theorem deals (he : 0 < e) (hu : e ≤ 1) (h : micro m e) : Keel.deals m e := by
  obtain ⟨l,hl,hb,y,hy,h⟩ := h
  refine ⟨1/2,y,by norm_num,hy,?_⟩
  filter_upwards [h,eventually_gt_atTop (4*depth l l)] with k hk hh
  obtain ⟨i,h₁,h₂,hs⟩ := select hl hh
  exact ⟨_,h₁,h₂,fun d hd => raise (hk d hd) he hu hd.1 hb (by omega) hs⟩

end XY.Square.Wake
