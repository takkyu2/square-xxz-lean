module

public import XXZ.MoorCash

/-!
# Ordering the volume and time requirements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable {G D l k : ℕ} {e m d : ℝ}

theorem base [NeZero G] (hl : 32 ≤ l) (hs : Size (Wake.radius l 0) e)
    (he : 0 < e) (he' : e ≤ 1) (hm : 100*e < m)
    (hc : cash (Wake.radius l 0) G y) (hk : l ≤ k) (hd : Ridge.Shell d k) :
    Wake.base m e y d k l := by
  let B := Wake.radius l 0
  have hB : 0 < B := by unfold B Wake.radius;positivity
  have hG := NeZero.pos G
  have hr : 0 < room B G := by unfold room; positivity
  filter_upwards [eventually_ge_atTop (10*B)] with L hL
  filter_upwards [eventually_ge_atTop ((B:ℝ)^3),eventually_gt_atTop 0] with β hb hβ
  refine ⟨B^16*G,by positivity,?_⟩
  filter_upwards [Kite.scale_test hd.1 hβ he hB L,
    fine_limit (1/2) (1+d) β L,Sun.mesh_small hr β (extra B G β L),
    Sun.mesh_small hr β (Sun.budget (1/2) (1+d) β L+fee exponent*(β*volume L))]
      with N ht hf hx hy
  intro _ M _ hB' hR h₄ h₅ h₆ h₇ hg hu hw
  subst d m e β
  obtain ⟨D,hD⟩ := hg
  have : NeZero D := ⟨fun hh => by rw [hh,mul_zero] at hD; exact NeZero.ne _ hD⟩
  have h₁ : M.n=B^16*(G*D) := by rw [hD,mul_assoc]
  have h₂ : Even (M.n*B) := by
    have hBe : Even B := even_two.pow_of_ne_zero (show Wake.depth l 0 ≠ 0 by rw [Wake.depth];omega)
    exact hBe.mul_left _
  have h₃ : B ≤ M.R := by
    rw [hR]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
      (le_self_pow₀ (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)) (by decide))
  have ha : Kite.Scale L N M.n B M.β M.d M.e :=
    ⟨⟨hd.1,hβ,hu⟩,hb,he,he',hs.large,ht⟩
  exact core ⟨⟨hs,hm,hd.2.1,hf,ha,hw.mono h₃,h₁,h₂,hy⟩,by omega,hx⟩ hc

end XY.Square.Moor
