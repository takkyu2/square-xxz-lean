module

public import XXZ.AzimuthEstimate
public import XXZ.DeletionMoving

/-!
# Fitting the full mesh to a single trial at a consecutive scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave
open Strand

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

def focus (k : ℕ) := down (k^10/2)

theorem Big.step_le (h : Big k) : focus k ≤ step k := by
  have := h.high
  have := h.many
  have := h.thin
  have := h.larger
  exact down_mono (by omega)

theorem Big.probe (h : Big k) (hn : k+1 ≤ n) (hn' : n ≤ (k+1)*2^((k+1)^10)) :
    focus k ≤ Deletion.probe n := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_succ k).trans_le hn
  rw [focus,down,Deletion.probe,inv_le_inv₀ (by positivity) (by positivity)]
  apply le_of_pow_le_pow_left₀ (n:=17) (by decide) (by positivity)
  rw [Real.rpow_inv_natCast_pow hn₀.le (by decide),← pow_mul]
  have hm : k+1 ≤ (2:ℕ)^(k+1) := (Nat.lt_two_pow_self).le
  have ha := h.next
  have hb := h.thin
  have hc := h.many
  have hd := h.larger
  have he := h.high
  exact_mod_cast hn'.trans ((Nat.mul_le_mul_right _ hm).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)))

theorem focused_tests (hp : p ∈ Drive.regular) (hr : 0 < r) (hu : r ≤ 1) (M J : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ q, ∀ᶠ L in atTop,
      Radius.Frame p q (focus k) δ L → ∀ᶠ c in 𝓝[>] (0:ℝ),
      ∀ E ψ, FieldGround q.1 q.2.1 q.2.2 c E L ψ →
        Tests ψ (Cloud.level p) r M J (k+1) := by
  obtain ⟨δ,hδ,h⟩ := Deletion.moving hp hr hu (caliber M J)
  obtain ⟨z₀,hz⟩ := eventually_atTop.1 h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [big,eventually_ge_atTop z₀] with k hk he
  intro q
  let S := Finset.Icc (k+1) ((k+1)*2^((k+1)^10))
  filter_upwards [(eventually_all_finset S).mpr fun u _ =>
    eventually_ge_atTop (u^(caliber M J+1))] with L hL hF
  have hm (u) (hh : u ∈ S) := mem_Icc.mp hh
  filter_upwards [(eventually_all_finset S).mpr fun u hv =>
    hz u (by have := (hm u hv).1; omega) q L (hL u hv)
      (hF.relax le_rfl (down_pos _) (hk.probe (hm u hv).1 (hm u hv).2))] with c hc
  intro E ψ hg u hx hy
  exact Weave.sample (hc u (mem_Icc.mpr ⟨hx,hy⟩)) hg

end XY.Square.Azimuth
