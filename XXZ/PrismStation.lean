module

public import XXZ.PrismBase

/-!
# The exact longitudinal correction to every antisymmetric test
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

theorem stationarity {F : Op (Site w.L)} (h : Fᴴ = -F) :
    (∑ e : Site w.L × Bool, (ev w.ψ (indexed w.L (aniso (ratio w)) e * F)).re) = 0 := by
  let H := hamiltonian w.t w.K (2*w.K) w.L
  have he : (ev w.ψ (H * F)).re = 0 := by
    have hh : Hᴴ = H := hamiltonian_hermitian ..
    rw [← br_ev,← mulVec_mulVec,← hh,← br_adj,show H *ᵥ w.ψ = _ from w.hg.eigen,
      smul_br,Complex.conj_ofReal,br_ev,Complex.re_ofReal_mul,skew_zero h,mul_zero]
  unfold H at he
  have eh (e : Site w.L × Bool) :
      (ev w.ψ (indexed w.L (piece w.t w.K (2*w.K)) e * F)).re =
        w.t / 2 * (ev w.ψ (indexed w.L (aniso (ratio w)) e * F)).re := by
    rw [piece_eq,Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,one_mul,ev_smul,ev_sub,
      ev_smul,show (w.t:ℂ)/2 = ((w.t/2:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,
      Complex.sub_re,Complex.re_ofReal_mul,skew_zero h,mul_zero,sub_zero]
  rw [box_eq,Finset.sum_mul,ev_sum,Complex.re_sum] at he
  simp only [eh,← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (by have := w.ht; positivity)

theorem away {B : Tile} (hij : i ≠ j)
    (hi : ∀ x ∈ B.2, i ≠ point w x) (hj : ∀ x ∈ B.2, j ≠ point w x)
    (ha : (part w B .z)ᴴ = -part w B .z) :
    (ev w.ψ (aniso d i j * part w B .z)).re = 0 := by
  have hc a := (out_part a hi).mul_left (out_part a hj)
  have hh : Commute (Dots.pair i j) (part w B .z) :=
    ((hc .x).add_left (hc .y)).add_left (hc .z)
  have ht : Commute (aniso d i j) (part w B .z) :=
    hh.add_left ((hc .z).smul_left _)
  apply skew_zero
  rw [conjTranspose_mul,ha,aniso_adj hij,neg_mul,ht.eq]

def zTest (w : World) (B : Tile) (e : Edge) :=
  (ev w.ψ (indexed w.L zz (sendEdge w e) * part w B .z)).re

theorem local_station {l : List Edge} {B : Tile}
    (hf : Fit B) (ho : odd B) (hn : l.Nodup) (hc : covers B.2 l) :
    ∀ᶠ w in large, Dots.total l (fun e => full w (fromEdge e) B) +
      (ratio w - 1) * Dots.total l (zTest w B) = 0 := by
  filter_upwards [sends hn,part_adjoint hf .z] with w hw h'
  rw [ite_eq_left ho] at h'
  let q := fun e : Site w.L × Bool =>
    (ev w.ψ (indexed w.L (aniso (ratio w)) e * part w B .z)).re
  rw [← total_mul,← total_add,show (0:ℝ) = Dots.total (l.map (sendEdge w)) q by
    rw [Dots.total,← List.sum_toFinset _ hw,Finset.sum_subset (Finset.subset_univ _)]
    · exact (stationarity h').symm
    intro e _ hn'
    have hd := missing hc (mt List.mem_toFinset.mpr hn')
    exact away (neighbor_ne _ _ _) (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) h',
    total_map]
  apply total_eq
  intro e _
  have hd : point w e.1 ≠ point w (e.1+step e.2) := by
    unfold point
    rw [project_add]
    exact neighbor_ne _ _ _
  simp only [fromEdge,bond_column w _ _ hd,q,indexed,sendEdge,link,point,project_add,
    aniso,Matrix.add_mul,Matrix.smul_mul,ev_add,Complex.add_re,ev_smul,
    show (ratio w:ℂ)-1 = ((ratio w-1:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,zTest]

end XY.Square.Dots.Prism
