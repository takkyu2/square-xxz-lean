module

public import XXZ.SeedInitial

/-!
# Finite tests in displacement coordinates and their infinite-volume limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reach

open Finset Matrix Selection Pulse.Iso Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {p z : Parameters} {ω η : State} {x y : Cell}

def span (x : Cell) := max x.1.natAbs x.2.natAbs

def width (C : ℝ) (j : ℕ) := C/(j:ℝ)^8

def Cap (C : ℝ) (m : ℕ) (ω : State) :=
  ∀ j : ℕ, 0 < j → ∀ x : Cell, 2^j ≤ span x → span x < m → (spatialW ω x).re ≤ width C j

def Tail (C : ℝ) (ω : State) :=
  ∀ j : ℕ, 0 < j → ∀ x : Cell, 2^j ≤ span x → (spatialW ω x).re ≤ width C j

def first (x : Cell) : Tile.Point := ((-x.1).toNat,(-x.2).toNat)
def last (x : Cell) : Tile.Point := (x.1.toNat,x.2.toNat)

theorem represent (x : Cell) : Tile.cell (last x) - Tile.cell (first x) = x := by
  ext <;> simp only [Tile.cell,last,first,Prod.fst_sub,Prod.snd_sub] <;> omega

theorem far_iff (d : ℕ) (u v : Tile.Point) :
    d ≤ span (Tile.cell v - Tile.cell u) ↔ Tile.apartAt d u v := by
  simp only [span,Tile.cell,Prod.fst_sub,Prod.snd_sub,Tile.apartAt]
  omega

theorem patch_iff :
    Tile.Quiet q.v δ C m ↔ 8*δ ≤ (amplitude q.state).re ∧ Cap C m q.state := by
  have he (u v : Tile.Point) : Tile.cross q.v (Tile.atSite q.L u) (Tile.atSite q.L v) =
      (spatialW q.state (Tile.cell v - Tile.cell u)).re :=
    congrArg Complex.re (Decay.uniform_eval q.uniform _ _)
  constructor
  · intro h
    refine ⟨(h.mag 0).trans_eq (align q _),?_⟩
    intro j hj x hx hm
    have hu : Tile.Grid m (first x) := by unfold Tile.Grid first; unfold span at hm; dsimp; omega
    have hv : Tile.Grid m (last x) := by unfold Tile.Grid last; unfold span at hm; dsimp; omega
    have ha := h.spatial j hj _ _ hu hv ((far_iff ..).mp (by rwa [represent]))
    rwa [he,represent] at ha
  rintro ⟨hm,hh⟩
  refine ⟨fun i => hm.trans_eq (align q i).symm,fun i => ?_,?_⟩
  · rw [← transverse_id q.real]
    exact link_le q.real q.unit _ _
  intro j hj u v hu hv ha
  rw [he]
  apply hh j hj _ ((far_iff ..).mpr ha)
  simp only [span,Tile.cell,Prod.fst_sub,Prod.snd_sub]
  unfold Tile.Grid at hu hv
  omega

theorem finite_span (m : ℕ) : {x : Cell | span x < m}.Finite := by
  apply (Set.finite_Icc ((-(m:ℤ),-(m:ℤ)) : Cell) ((m:ℤ),(m:ℤ))).subset
  intro x hx
  change max _ _ < m at hx
  exact ⟨⟨by dsimp; omega,by dsimp; omega⟩,⟨by dsimp; omega,by dsimp; omega⟩⟩

theorem pad_large : Tendsto pad atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  exact le_trans (show n ≤ 50*n+1 by omega) (Tile.binary _)

theorem continuous_W (x : Cell) : Continuous (fun v => (spatialW v x).re) := by
  unfold spatialW
  fun_prop

theorem limit_cap {v : ℕ → State} {w : ℕ → ℕ} (hl : Tendsto v atTop (𝓝 ω))
    (hw : Tendsto w atTop atTop) (hc : ∀ i, Cap C (w i) (v i)) : Tail C ω := by
  intro j hj x hx
  apply le_of_tendsto (((continuous_W x).tendsto _).comp hl)
  filter_upwards [hw.eventually (eventually_gt_atTop (span x))] with i hi
  exact hc i j hj x hx hi

theorem width_limit (C : ℝ) : Tendsto (width C) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0) (α:=ℝ)).comp
    tendsto_natCast_atTop_atTop)

end XY.Square.Reach
