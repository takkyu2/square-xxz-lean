module

public import XXZ.DriveSandwich

/-!
# Affine continuation after the ordered volume and window limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open scoped Filter

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

variable {𝒱 : Ultrafilter ℕ} {g₀ : ℕ → ℝ → ℝ}

theorem affine_limit (ht : 0 < p.1) (hb : UnitSoft l β)
    (hv : (𝒱 : Filter ℕ) ≤ atTop) (hg : ∀ R, Sandwich l β R (g₀ R)) :
    ∀ a, 0 < a → Tendsto (fun R => g₀ R a) 𝒱 (𝓝 (a*magnetization p - magnetization p^2)) := by
  let f := fun x => limUnder (𝒱 : Filter ℕ) (fun R => g₀ R x)
  have he (x) (hx : 0 < x) : Tendsto (fun R => g₀ R x) 𝒱 (𝓝 (f x)) := by
    apply bounded_limit (a:=x+4)
    refine Eventually.of_forall fun R => abs_le.mpr ⟨?_,?_⟩
    · have hm : 0 ≤ magnetization p := M_nonneg ..
      linarith only [(hg R).low x hx,(measure_bounds hb R).2,hx,mul_nonneg hx.le hm]
    exact ((hg R).upper hx).trans (by linarith)
  have hh : Ray.Envelope f := by
    apply Ray.Envelope.limit (a:=g₀) (l:=(𝒱 : Filter ℕ)) (fun R => (hg R).analytic) he
    exact fun R _ => ⟨R,Eventually.of_forall fun n x hx hl => ((hg n).upper hx).trans hl⟩
  have hi : ∀ᶠ x in atTop, f x = x*magnetization p + -(magnetization p^2) := by
    filter_upwards [eventually_gt_atTop (2*magnetization p),eventually_gt_atTop 0] with x hx hx'
    rw [← sub_eq_add_neg]
    apply le_antisymm (le_of_tendsto (he x hx') (Eventually.of_forall fun R => (hg R).line hx))
    apply le_of_forall_pos_le_add
    intro ε hε
    apply ge_of_tendsto ((he x hx').add_const ε)
    filter_upwards [(measure_cap ht hb hε).filter_mono hv] with R hR
    linarith only [(hg R).low x hx',hR]
  intro a ha
  rw [sub_eq_add_neg,← hh.rigid hi a ha]
  exact he a ha

theorem full_square (ht : 0 < p.1) (hp : |p.2.1| < 2*p.1)
    (l : Road (𝒰 : Filter ι) p) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ α, UnitSoft l α → magnetization p^2 - ε < measure l R α := by
  obtain ⟨β,hb,hw⟩ := peak_soft l ht (Selection.plane_agreement ht hp _)
  choose g hg using sandwich ht hp hb hw
  by_contra hn
  let D := {R | ¬∀ α, UnitSoft l α → magnetization p^2 - ε < measure l R α}
  let F := (atTop : Filter ℕ) ⊓ 𝓟 D
  have : F.NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
  let V := Ultrafilter.of F
  have hv : (V : Filter ℕ) ≤ atTop := (Ultrafilter.of_le F).trans inf_le_left
  have hd : ∀ᶠ R in (V : Filter ℕ), R ∈ D :=
    eventually_mem_set.mpr (Ultrafilter.of_le F (mem_inf_of_right (mem_principal_self D)))
  have hm : 0 ≤ magnetization p := M_nonneg ..
  let a := ε / (4*(1+magnetization p))
  have ha : 0 < a := by unfold a; positivity
  have hz : a * (4*(1+magnetization p)) = ε := div_mul_cancel₀ _ (by positivity)
  have hh := affine_limit ht hb hv hg a ha
  obtain ⟨R,hR,h₁,h₂⟩ := (hd.and ((hh.eventually (ge_mem_nhds
    (lt_add_of_pos_right _ (show 0 < ε/4 by positivity)))).and
      ((stepSize_zero.mono_left hv).eventually (ge_mem_nhds (show 0 < ε/8 by positivity))))).exists
  apply hR
  intro u hu
  linarith only [h₁,h₂,hz,he,(hg R).test a ha u hu]

end XY.Square.Drive
