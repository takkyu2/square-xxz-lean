module

public import XXZ.DrivePolarized

/-!
# Lossless pulse readout at every maximum
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem Optimal.clear (h : Optimal l (score l R a b) α) (ha : 0 < a)
    (ht : 0 < p.1) (hp : Suitable p) (hu : Trial d α) (hb : peakTrial d β) : Clear d α := by
  obtain ⟨N,hn⟩ := Band.slow d ht hp
  obtain ⟨hh,hz⟩ := h.face (score_bound ..) (score_h l R a b)
  have he := face_cross ha hh h.1.1.mild hz hn.toScope
  have hc := real_limit ((tx_low ht hn hu hb).pair ((x_bound l).map hu.flat.small))
  have hx := hc.add he
  simp only [sub_br,Complex.sub_re,xField,Complex.zero_re,add_zero,sub_add_cancel] at hx
  refine ⟨hu.flat,squeeze_zero (fun i => mass_nonneg _) (fun i => ?_) hx⟩
  rw [br_flip,Complex.conj_re,br_ev]
  exact cold_higher _ _ (inv_pos.mpr (d.pos i)).le

end XY.Square.Drive
