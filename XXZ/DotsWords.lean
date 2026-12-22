module

public import XXZ.DotsWorld

/-!
# Pauli strings, real parts and reflection on finite supports
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {x y : Cell} {f : Cell → Cell}

abbrev Stroke (α : Type) := List (α × Dye)
abbrev Tint := List Dye

def run (w : World) : Stroke Cell → Op (Site w.L)
  | [] => 1
  | (p,a)::u => ink w p a * run w u

theorem run_append (w : World) (u v) : run w (u ++ v) = run w u * run w v := by
  induction u with
  | nil => simp [run]
  | cons a l ih => simp [run,ih,mul_assoc]

theorem run_adj (w : World) (u) : (run w u)ᴴ = run w u.reverse := by
  induction u with
  | nil => simp [run]
  | cons a l ih =>
    rw [List.reverse_cons,run_append,run,conjTranspose_mul,ih,herm,run,run,mul_one]

theorem run_unit (w : World) (u) : (run w u)ᴴ * run w u = 1 := by
  induction u with
  | nil => simp [run]
  | cons a l ih =>
    rw [run,conjTranspose_mul,herm,← Matrix.mul_assoc,Matrix.mul_assoc (run w l)ᴴ,ink,sq,mul_one,ih]

theorem run_norm (w : World) (u) : ‖ev w.ψ (run w u)‖ ≤ 1 := by
  have hu := ev_square w.ψ (run w u)
  rw [run_unit,ev_one,w.hg.1,Complex.ofReal_inj] at hu
  exact (ev_bound ..).trans (by rw [← hu,w.hg.1]; norm_num)

theorem apart (h : x ≠ y) : ∀ᶠ w in large, point w x ≠ point w y :=
  (show Tendsto World.L large atTop from tendsto_comap).eventually
    ((project_eventually_eq x y).mono fun _ hL he => h (hL he))

theorem run_off (x : Cell) (a) (u : Stroke Cell) (h : x ∉ u.map Prod.fst) :
    ∀ᶠ w in large, Commute (ink w x a) (run w u) := by
  induction u with
  | nil => simp [run]
  | cons k l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    filter_upwards [apart h.1,ih h.2] with w hw h'
    rw [run]
    exact (separate hw _ _).mul_right h'

theorem run_real (u : Stroke Cell) (h : (u.map Prod.fst).Nodup) :
    ∀ᶠ w in large, (run w u)ᴴ = run w u := by
  induction u with
  | nil => simp [run]
  | cons k l ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    filter_upwards [run_off _ k.2 _ h.1,ih h.2] with w hw h'
    rw [run,conjTranspose_mul,herm,h']
    exact hw.symm

theorem run_permute {u v : Stroke Cell} (h : u.Perm v) (hn : (u.map Prod.fst).Nodup) :
    ∀ᶠ w in large, run w u = run w v := by
  induction h with
  | nil => simp
  | cons x h ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    filter_upwards [ih hn.2] with w hw
    rw [run,run,hw]
  | swap x y l =>
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hn
    filter_upwards [apart hn.1.1] with w hw
    simp only [run,← mul_assoc]
    unfold ink
    rw [(separate hw y.2 x.2).eq]
  | trans h k ih ih' =>
    exact (ih hn).and (ih' ((h.map _).nodup_iff.mp hn)) |>.mono fun _ e => e.1.trans e.2

theorem twin_run (u : Stroke Cell) (h : ∀ x ∈ u, 0 ≤ x.1.1) :
    ∀ᶠ w in large, Twins (Mirror.line w.hl false 0) (run w u)
      (((-1:ℂ)^u.length) • run w (u.map fun t => (wall t.1,t.2))) := by
  induction u with
  | nil => simpa [run] using (Eventually.of_forall (f:=large)
      (fun w => Twins.one (Mirror.line w.hl false 0)))
  | cons k l ih =>
    filter_upwards [left_ink _ (h k List.mem_cons_self) k.2,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))] with w hw h'
    simpa only [run,List.map_cons,List.length_cons,pow_succ,Matrix.mul_smul,
      neg_mul,mul_neg_one,neg_smul,smul_neg] using hw.mul h'

end XY.Square.Dots
