module

public import XXZ.DotsSparse

/-!
# Stationarity at the determinant columns of the dual certificate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

open Instrument

variable {B : Tile} {x y : Cell}

theorem skew_zero {F : Op (Site w.L)} (h : Fᴴ = -F) : (ev w.ψ F).re = 0 := by
  have he := congrArg Complex.re (ev_adjoint w.ψ F)
  rw [h,ev_neg,Complex.neg_re,Complex.conj_re] at he
  linarith

theorem stationary (hi : w.Iso) {F : Op (Site w.L)} (h : Fᴴ = -F) :
    (∑ e : Site w.L × Bool, (ev w.ψ (indexed w.L pair e * F)).re) = 0 := by
  let H := hamiltonian w.t (2*w.t) (2*(2*w.t)) w.L
  have he : (ev w.ψ (H * F)).re = 0 := by
    have hh : Hᴴ = H := hamiltonian_hermitian ..
    rw [← br_ev,← mulVec_mulVec,← hh,← br_adj,show H *ᵥ w.ψ = _ from (w.at_iso hi).eigen,smul_br,Complex.conj_ofReal,
      br_ev,Complex.re_ofReal_mul,skew_zero h,mul_zero]
  unfold H at he
  have eh (e : Site w.L × Bool) : (ev w.ψ (indexed w.L
      (piece w.t (2*w.t) (2*(2*w.t))) e * F)).re =
      w.t / 2 * (ev w.ψ (indexed w.L pair e * F)).re := by
    rw [indexed,bond w.hl,Matrix.smul_mul,Matrix.sub_mul,one_mul,ev_smul,ev_sub,
      show (w.t:ℂ)/2 = ((w.t/2:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,
      Complex.sub_re,skew_zero h,sub_zero]
    rfl
  rw [box_eq,Finset.sum_mul,ev_sum,Complex.re_sum] at he
  simp only [eh,← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (by have hh := w.ht; positivity)

theorem pair_adj {i j : Site L} (h : i ≠ j) : (pair i j)ᴴ = pair i j := by
  simp only [pair,conjTranspose_add,conjTranspose_mul,herm]
  rw [(separate h.symm .x .x).eq,(separate h.symm .y .y).eq,(separate h.symm .z .z).eq]

theorem bond_column (w : World) (x y) (h : point w x ≠ point w y) (B) :
    full w (0,[x,y]) B = (ev w.ψ (link w x y * part w B .z)).re := by
  have he : part w (0,[x,y]) .z = link w x y := by
    have hh := draw_matching w [(x,y)]
    simp only [part,art,List.length_cons,List.length_nil,show twist 2 = 1 by simp [twist]]
    change (1:ℂ) • draw w (flat [(x,y)]) (fill [(x,y)].length (tops 0 .z)) = _
    rw [one_smul,hh]
    simp [chain]
  have hz (c) (hc : c = Dye.x ∨ c = Dye.y) : part w (0,[x,y]) c = 0 := by
    rcases hc with rfl|rfl <;> simp [part,art,row,tops,fill,draw]
  simp only [full,gram,he,hz .x (.inl rfl),hz .y (.inr rfl),conjTranspose_zero,zero_mul,
    empty_ev,Complex.zero_re,zero_add,link,pair_adj h]

theorem out_run {i : Site w.L} (a) (u : Stroke Cell) (hu : ∀ x ∈ u, i ≠ point w x.1) :
    Commute (spin i a) (run w u) := by
  induction u with
  | nil => simp [run]
  | cons x u ih =>
    rw [run]
    exact (separate (hu x List.mem_cons_self) _ _).mul_right
      (ih (fun y hy => hu _ (List.mem_cons_of_mem _ hy)))

theorem out_part {i : Site w.L} (a) (hu : ∀ x ∈ B.2, i ≠ point w x) :
    Commute (spin i a) (part w B .z) := by
  unfold part art
  apply Commute.smul_right
  generalize row _ _ _ = s
  induction s with
  | nil => simp [draw]
  | cons z l ih =>
    rw [draw]
    exact ((out_run a _ (fun _ h => hu _ (List.of_mem_zip h).1)).smul_right _).add_right ih

theorem outside {i j : Site w.L} (hij : i ≠ j)
    (hi : ∀ x ∈ B.2, i ≠ point w x) (hj : ∀ x ∈ B.2, j ≠ point w x)
    (ha : (part w B .z)ᴴ = -part w B .z) :
    (ev w.ψ (pair i j * part w B .z)).re = 0 := by
  have hc a := (out_part a hi).mul_left (out_part a hj)
  have hh : Commute (pair i j) (part w B .z) :=
    ((hc .x).add_left (hc .y)).add_left (hc .z)
  apply skew_zero
  rw [conjTranspose_mul,ha,pair_adj hij,neg_mul,hh.eq]

end XY.Square.Dots
