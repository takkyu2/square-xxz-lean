module

public import XXZ.HullCold

/-!
# Deducing the linear width in the original units from the local bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Hull

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail Mast
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {m e x y : ℝ} {g T : ℕ}

theorem gain (h : Cusp.Base (1/2) 1 m)
    (hl : ∀ e, 0 < e → 100*e < m → Hull.offers m e) :
    ∃ b : ℝ, 0 < b ∧ Ridge.Gain b := by
  obtain ⟨e,c,he,hm,hc,ht⟩ := Ridge.common h
  obtain ⟨a,x,y,C,ha,hx,hy,hC,hp⟩ := hl e he hm
  have hb := slope_pos ha hx hy hc hC
  refine ⟨slope a x y c C,hb,?_⟩
  filter_upwards [ht,hp,eventually_ge_atTop 30,
    Mast.eventual (Stock.positive ha hx hy) hc C] with k ht hp hk hr
  intro d hd
  have h₁ : Ice.Calm (1/2) (1+d) m e c ((2^k)^4) := by
    have aux {X Y : ℕ} [NeZero X] [NeZero Y] (h : X=Y) :
        Ice.Calm (1/2) (1+d) m e c X → Ice.Calm (1/2) (1+d) m e c Y := by
      subst Y; exact id
    exact aux (pow_mul (2:ℕ) k 4) (ht _ hd _ (by omega))
  have h₂ : Constants m e a x y c C d k :=
    ⟨ha,hx,hy,hc,hC,by linarith,hk,hd,hr _ hd⟩
  exact (cold h₂ (hp _ hd) (ht _ hd _ le_rfl) h₁).width
    (by norm_num) (by linarith [hd.1]) (mul_pos hb hd.1)

theorem linear (h : Cusp.Base (1/2) 1 m)
    (hl : ∀ e, 0 < e → 100*e < m → Hull.offers m e) :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ t K,
      0 < t → 1 < XY.Square.delta t K → XY.Square.delta t K < 1+δ →
        b*(XY.Square.delta t K-1) ≤ XY.Square.width t K / J t := by
  obtain ⟨b,hb,hg⟩ := gain h hl
  obtain ⟨δ,hδ,hu,h⟩ := Ridge.in_units hg
  exact ⟨b,δ,hb,hδ,hu,h⟩

end XY.Square.Hull
