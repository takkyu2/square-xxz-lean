module

public import XXZ.KickSupport

/-!
# Continuation from saturation on a half-line to vanishing pinning field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pulse Faint Pulse.Iso

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}
variable {p q : Parameters} {L : ℕ} {ψ χ : Wave (Site L)} {Y : Op (Site L)}
variable {ι : Type}
variable {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {α β γ : Vecs l} {P Q : Ops l}
  {d : Clock l} {m j : Pts l} {G H₁ H₂ : ProbeValue l} {g₀ : ℝ → ℝ}

def spot (m : Pts l) : ProbeValue l := fun i v => Pulse.val v (W (m i))

theorem spot_bound (m : Pts l) (i) (v) (hv : mass v = 1) : |spot m i v| ≤ 1 :=
  (probe_W _).size _ hv

theorem Support.equal (h : Support d m G g₀)
    (hi : ∀ x : ℝ, C < x → ∀ α, Flat d α → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in (𝒰 : Filter ι), x*spot m i (α i) + G i (α i) ≤ x*a + b + ε)
    (hl : ∀ x : ℝ, C < x → ∀ ε : ℝ, 0 < ε → ∃ α, Trial d α ∧
      ∀ᶠ i in (𝒰 : Filter ι), x*a + b ≤ x*spot m i (α i) + G i (α i) + ε) :
    ∀ x, 0 < x → g₀ x = x*a + b := by
  apply h.analytic.rigid
  filter_upwards [eventually_gt_atTop C,eventually_gt_atTop 0] with x hx hx'
  obtain ⟨v,hv,hv'⟩ := h.high x hx'
  apply le_antisymm
  · by_contra! he
    have hp : 0 < (g₀ x - (x*a+b))/3 := by linarith
    obtain ⟨i,h₁,h₂⟩ := ((hv' _ hp).and (hi x hx v hv _ hp)).exists
    unfold spot at h₂
    linarith
  by_contra! he
  have hp : 0 < (x*a+b-g₀ x)/3 := by linarith
  obtain ⟨u,hu,hu'⟩ := hl x hx _ hp
  obtain ⟨i,h₁,h₂⟩ := (hu'.and (h.low x hx' u hu _ hp)).exists
  unfold spot at h₁
  linarith

theorem Code.cut (hc : Code d G) (m : Pts l)
    (hi : ∀ x : ℝ, C < x → ∀ α, Flat d α → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in (𝒰 : Filter ι), x*spot m i (α i) + G i (α i) ≤ x*a + b + ε)
    (hl : ∀ x : ℝ, C < x → ∀ ε : ℝ, 0 < ε → ∃ α, Trial d α ∧
      ∀ᶠ i in (𝒰 : Filter ι), x*a + b ≤ x*spot m i (α i) + G i (α i) + ε)
    (hu : Trial d α) (he : 0 < ε) :
    ∀ᶠ i in (𝒰 : Filter ι), G i (α i) ≤ b + ε := by
  obtain ⟨g,hg⟩ := hc.support m
  let x := ε / (2*(|a|+1))
  have hx : 0 < x := by unfold x; positivity
  have heq := hg.equal hi hl _ hx
  filter_upwards [hu.unit,hg.low _ hx α hu _ (half_pos he)] with i hm hi
  have hu' := (abs_le.mp (spot_bound m i _ hm)).1
  unfold spot at hu'
  have hh : x*(|a|+1) = ε/2 := by unfold x; field_simp
  linarith only [hi,heq,hh,mul_le_mul_of_nonneg_left hu' hx.le,
    mul_le_mul_of_nonneg_left (le_abs_self a) hx.le]

end XY.Square.Kick
