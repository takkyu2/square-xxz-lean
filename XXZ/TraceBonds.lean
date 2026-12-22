module

public import XXZ.TraceStep

/-!
# All and only the incident bonds contribute to the local derivative
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

theorem out_tint {B : Dots.Tile} {i : Site w.L} (a c) (hu : ∀ x ∈ B.2, i ≠ Dots.point w x) :
    Commute (Dots.spin i a) (part w B c) := by
  unfold part art
  apply Commute.smul_right
  generalize Dots.row _ _ _ = s
  induction s with
  | nil => simp [draw]
  | cons z l ih =>
    rw [draw]
    exact ((out_run a _ (fun _ h => hu _ (List.of_mem_zip h).1)).smul_right _).add_right ih

def partialOp (w : World) (A : Op (Site w.L)) (e : Site w.L × Bool) :=
    (2:ℂ)⁻¹ • adOp (indexed w.L Dots.pair e) A

theorem deriv_sum (w : World) (A : Op (Site w.L)) :
    deriv w A = ∑ e, partialOp w A e := by
  have h : (w.t:ℂ) ≠ 0 := by exact_mod_cast w.ht.ne'
  rw [deriv,H,box_eq,sum_ad,Finset.smul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [partialOp,indexed,indexed,Dots.bond w.hl,smul_ad,sub_ad,
    show adOp 1 A = 0 by simp [adOp],sub_zero,smul_smul,div_eq_mul_inv,← mul_assoc,
    inv_mul_cancel₀ h,one_mul]

theorem exhaust {B : Dots.Tile} {l : List Dots.Edge} (hn : l.Nodup) (hc : covers B.2 l) (c) :
    ∀ᶠ w in large, deriv w (part w B c) =
      Dots.total l (fun e => localStep w e.1 (e.1+step e.2) (part w B c)) := by
  filter_upwards [sends hn] with w hw
  let q := partialOp w (part w B c)
  have he : Dots.total l (fun e => localStep w e.1 (e.1+step e.2) (part w B c)) =
      Dots.total (l.map (sendEdge w)) q := by
    rw [total_map]
    apply total_eq
    intro e _
    simp only [localStep,Dots.link,Dots.point,project_add,q,partialOp,indexed,sendEdge]
  rw [he,Dots.total,← List.sum_toFinset _ hw,Finset.sum_subset (Finset.subset_univ _),deriv_sum]
  intro e _ hn'
  have hd := missing hc (mt List.mem_toFinset.mpr hn')
  have hi (a) := (out_tint (w:=w) (B:=B) a c (fun x hx => (hd x hx).1)).mul_left
    (out_tint (w:=w) (B:=B) a c (fun x hx => (hd x hx).2))
  have hh : Commute (indexed w.L Dots.pair e) (part w B c) :=
    ((hi .x).add_left (hi .y)).add_left (hi .z)
  rw [partialOp,adOp,hh.eq,sub_self,smul_zero]

def offset (p : Cell) (e : Dots.Edge) : Dots.Edge := (p+e.1,e.2)

theorem offset_inj (p : Cell) : Function.Injective (offset p) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [offset] using h

theorem shift_cover (p : Cell) {u : List Cell} {l : List Dots.Edge} (h : covers u l) :
    covers (u.map (plus p)) (l.map (offset p)) := by
  simp only [covers,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem] at h ⊢
  intro y hy b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ⟨List.mem_map.mpr ⟨_,(h x hx b hb).1,rfl⟩,List.mem_map.mpr ⟨_,(h x hx b hb).2,
    Prod.ext (by simp [offset,plus,add_sub_assoc]) rfl⟩⟩

end XY.Square.Bands.Spins
