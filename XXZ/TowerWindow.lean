module

public import XXZ.TowerBulk

/-!
# A fixed positive radial margin persists in each finite window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin.Net

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator ComplexOrder
open Selection

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}
variable {ι : Type} {U : Ultrafilter ι}
variable (q : Net U p)

theorem wide_value (ψ : Wave (Site L)) (n : ℕ) :
    mass (wide L n false *ᵥ ψ) = window (inBox L ψ) (univ.map (liftSite n)) := by
  rw [wide,smul_mulVec,mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    inv_pow,mass_collective,window,card_map,card_univ,div_eq_inv_mul,Finset.sum_map]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_map]
  apply sum_congr rfl
  intro y _
  rw [br_mul,ladder_adj,Bool.not_false,← hop,← hop_word]
  rfl

theorem radial (ha : Agree p.1 p.2.1 p.2.2) (hr : r < magnetization p ^ 2/4) (n : ℕ) :
    ∀ᶠ i in (U : Filter ι), r < mass (wide (q.L i) n false *ᵥ q.wave i) := by
  obtain ⟨ω,hω,hw⟩ := q.wave_limit
  obtain ⟨η,hη,he,_⟩ := M_attained p.1 p.2.1 p.2.2
  let F := univ.map (liftSite n)
  have hl : r < window ω F := by
    apply hr.trans_le
    rw [magnetization,← hη.1.condensate_eq he,ha.condensate_eq hη.1 hω]
    exact XY.condensate_le hω.1 (univ_nonempty.map)
  filter_upwards [(((continuous_window F).tendsto _).comp hw).eventually (lt_mem_nhds hl)] with i hi
  rwa [wide_value]

end XY.Square.Pin.Net
