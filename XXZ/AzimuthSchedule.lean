module

public import XXZ.AzimuthDepth

/-!
# Direction estimate from a local order panel and an averaged light-current estimate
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

theorem Big.little (d : Big k) (hp : Panel p q L (size (k+1)) (step k) ε)
    (hc : Cloud.fee q ≤ (2:ℝ)^k) :
    Sampled q (size (k+1)) (step k) (windowMap L (size k)) := by
  have hn := size_mono (Nat.le_succ k)
  refine ⟨(embed (hn.trans hp.fits)).injective,?_,d.ample hc le_rfl⟩
  intro i
  obtain ⟨x,hx,he⟩ := inside i L
  exact ⟨x,hx.trans (Nat.add_le_add_right hn _),he⟩

theorem Big.low (d : Big k) (hp : Panel p q L (size (k+1)) (step k) ε)
    (hc : Cloud.fee q / q.1 ≤ (2:ℝ)^k) (hq : 0 < q.1) (hh : |h| ≤ 1)
    (hg : FieldGround q.1 q.2.1 q.2.2 h E L ψ) (ht : Light ψ q.1 q.2.1 q.2.2 h E (k+1)) :
    len (flux (wide L (size k) false) (wide L (size (k+1)) false) *ᵥ ψ) ≤ down (3*(k+1)^6) := by
  have hs := sample_rules (down_pos (2*k^10-1)).le hh q E L
  have ha := many_wide d.two le_rfl ((size_mono (Nat.le_succ _)).trans hp.fits)
  have hb := many_wide d.two (Nat.le_succ k) hp.fits
  have hv : Strand.Base (gapOp q.1 q.2.1 q.2.2 h E L) ψ :=
    ⟨hg.unit,gap_hermitian ..,hg.zero,hg.lower⟩
  apply le_of_sq_le_sq _ (down_pos _).le
  refine (flux_test (b:=down (8*(k+1)^6)) hs ha hb ha.le hb.le hv (d.price hq hc) ?_).trans ?_
  · intro w hw hw'
    have hu := d.two.trans (Nat.le_succ k)
    exact mean_test (windowMap L (size k)) (windowMap L (size (k+1))) fun i j =>
      ht _ (fits_patch hu (Nat.le_succ _) _ i) _ (fits_patch hu le_rfl _ j) _ hw hw'
  rw [down_pow]
  have h₁ := d.many
  have h₂ := d.larger
  have := d.high
  exact spend (n:=1) (by norm_num) (by omega)

theorem Big.compare (d : Big k) (hp : Panel p q L (size (k+1)) (step k) ε)
    (hc : Cloud.fee q ≤ (2:ℝ)^k) (hf : Cloud.fee q / q.1 ≤ (2:ℝ)^k) (hq : 0 < q.1)
    (hh : |h| ≤ 1) (hm : 4*|h| * ‖XY.transverse (Site L)‖ ≤ step k^16)
    (he : 8*ε ≤ Cloud.level p) (ha : 4*tail k ≤ Cloud.level p/2)
    (hg : FieldGround q.1 q.2.1 q.2.2 h E L ψ) (ht : Light ψ q.1 q.2.1 q.2.2 h E (k+1)) :
    len ((direction L k-direction L (k+1)) *ᵥ ψ) ≤ 2*tail k := by
  have hs := sample_rules (down_pos (2*k^10-1)).le hh q E L
  have hA := many_wide d.two le_rfl ((size_mono (Nat.le_succ _)).trans hp.fits)
  have hB := many_wide d.two (Nat.le_succ k) hp.fits
  have hv : Strand.Base (gapOp q.1 q.2.1 q.2.2 h E L) ψ :=
    ⟨hg.unit,gap_hermitian ..,hg.zero,hg.lower⟩
  refine hs.across hA hB hA.le hB.le hv (by positivity : 0 ≤ step k^4/2)
    ?_ (d.low hp hf hq hh hg ht) (d.cap hc ha)
  intro w hw hw'
  apply close_of_panel hp (d.little hp hc) he hw
  have h₁ : step k^16 ≤ step k^4 :=
    pow_le_pow_of_le_one hp.pos.le (hp.le.trans hp.cap) (by decide)
  linarith only [h₁,move_field hg hw,hw',hm]

end XY.Square.Azimuth
