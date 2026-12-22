module

public import XXZ.DriveWindow

/-!
# The averaged real field preserves the closed low-energy space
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

theorem double_adj (hh : H.IsHermitian) (A : Op X) :
    adOp A (adOp Aᴴ H) = (adOp Aᴴ (adOp A H))ᴴ := by
  simp only [adOp,conjTranspose_mul,conjTranspose_sub,conjTranspose_conjTranspose,hh.eq]
  noncomm_ring

theorem raised_avg (hn : Scope l N) (h : Soft l α) :
    Mild l (fun i => (avg l N i)ᴴ *ᵥ α i) := by
  apply h.map (D:=1) (Eventually.of_forall fun i => by
    rw [← star_eq_conjTranspose,norm_star]; exact wide_norm ..)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hn.cheap 32)
  filter_upwards [hn.inj] with i hi
  rw [conjTranspose_conjTranspose,double_adj (free_h _ _),← star_eq_conjTranspose,
    norm_star,free_delta]
  exact Tower.multiple hi _ _ _ (by norm_num)

theorem tx_bound (l : Road (𝒰 : Filter ι) p) (N : ι → ℕ) : Bound l (tx l N) :=
  ⟨2*1,Eventually.of_forall fun _ => ax_norm (wide_norm ..)⟩

theorem tx_mild (hn : Scope l N) (h : Mild l α) :
    Mild l (fun i => tx l N i *ᵥ α i) := by
  obtain ⟨β,hb,he⟩ := h
  have hh : Mild l (fun i => tx l N i *ᵥ β i) := by
    simpa only [tx,ax,add_mulVec] using (hn.ad hb).add (raised_avg hn hb)
  obtain ⟨v,hv,hv'⟩ := hh
  obtain ⟨b,hu⟩ := tx_bound l N
  exact ⟨v,hv,by simpa only [mulVec_sub,sub_add_sub_cancel] using hv'.add (he.map (A₁:=tx l N) hu)⟩

end XY.Square.Drive
