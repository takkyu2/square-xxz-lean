module

public import XXZ.KickFees
public import XXZ.KickActive

/-!
# A holomorphic support function between the two energy scales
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

structure Support (d : Clock l) (m : Pts l) (G : ProbeValue l) (g : ℝ → ℝ) : Prop where
  analytic : Envelope g
  high : ∀ x, 0 < x → ∃ α, Flat d α ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in (𝒰 : Filter ι), g x ≤ x*Pulse.val (α i) (W (m i)) + G i (α i) + ε
  low : ∀ x, 0 < x → ∀ α, Trial d α → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in (𝒰 : Filter ι), x*Pulse.val (α i) (W (m i)) + G i (α i) ≤ g x + ε

theorem Code.support (hc : Code d G) (m : Pts l) : ∃ g, Support d m G g := by
  obtain ⟨n,P,hn,h,hs⟩ := hc
  choose g hg using fee_limit h m
  refine ⟨g,?_,?_,?_⟩
  · let f : ι → ℝ → ℝ := fun i => if Stable (main d n P i) then fee d m (main d n P) i else 0
    apply Envelope.limit (l:=(𝒰 : Filter ι)) (a:=f)
    · intro i
      unfold f
      split
      · have := d.pos i
        exact envelope (stem_vertical d m i) (by assumption) (by positivity)
      change Envelope (fun _ => 0)
      simpa using affine 0 0
    · intro x _
      exact (hg x).congr' (hs.mono fun i hi => by simp [f,hi])
    intro R _
    obtain ⟨a,ha⟩ := h.bounded
    refine ⟨R+a,?_⟩
    filter_upwards [hs,ha] with i hi hj x hx hR
    simp only [f,ite_eq_left hi]
    exact (fee_le d m hi hx).trans (add_le_add hR (abs_le.mp hj).2)
  · intro x _
    obtain ⟨Q,hq,he⟩ := h.force m x
    obtain ⟨v,hv,hb⟩ := hq.upper hn
    refine ⟨v,hv,?_⟩
    intro ε hε
    filter_upwards [hb _ (half_pos hε),(hg x).eventually (le_mem_nhds
      (show g x-ε/2 < g x by linarith))] with i hi hj
    rw [he i] at hj
    linarith
  intro x _ u hu ε hε
  obtain ⟨Q,hq,he⟩ := h.force m x
  filter_upwards [hq.test hu (half_pos hε),(hg x).eventually (ge_mem_nhds
    (show g x < g x + ε/2 by linarith))] with i hi hj
  rw [he i] at hj
  linarith

end XY.Square.Kick
