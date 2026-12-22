module

public import XXZ.PrismStation

/-!
# Longitudinal terms and their signed coefficients in the stationary rows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Atlas

def source (e : Equation) (w : World) :=
  if focus (tile e.center) (e.terms.map Contact.edge) then
    (e.scale:ℝ) * Dots.total (e.terms.map Contact.edge) (zTest w (tile e.center))
  else 0

theorem source_eq (e : Equation) :
    ∀ᶠ w in large, e.value w = (1-ratio w) * source e w := by
  by_cases h : focus (tile e.center) (e.terms.map Contact.edge) = true
  · have h' := h
    simp only [focus,Bool.and_eq_true,decide_eq_true_eq] at h'
    filter_upwards [local_station (valid_tile h'.1.1.1) h'.1.1.2 h'.1.2 h'.2] with w hw
    rw [Equation.value,source,ite_eq_left h,ite_eq_left h]
    linear_combination (e.scale:ℝ) * hw
  exact Eventually.of_forall fun w => by rw [Equation.value,source,ite_eq_right h,ite_eq_right h,mul_zero]

def correction (l : List Equation) (w : World) := Dots.total l fun e => source e w

theorem correction_eq (l) : ∀ᶠ w in large, charges l w = (1-ratio w) * correction l w := by
  filter_upwards [all_in (l:=l) (fun e _ => source_eq e)] with w hw
  rw [charges,correction,← total_mul]
  exact total_eq hw

theorem zz_run (w : World) (e : Edge) :
    indexed w.L zz (sendEdge w e) =
    run w [(e.1,.z),(e.1+step e.2,.z)] := by
  simp only [run,ink,point,project_add,indexed,zz,sendEdge,mul_one]

theorem draw_abs (w : World) (l : Stroke Cell) (v : List Cell) (s : Pattern) :
    ‖ev w.ψ (run w l * draw w v s)‖ ≤ s.length := by
  induction s with
  | nil => simp [draw]
  | cons a l ih =>
    rw [draw,Matrix.mul_add,ev_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.mul_smul,ev_smul,norm_mul,show ‖sgn a.1‖ = 1 by cases a.1 <;> simp [sgn],
      one_mul,← run_append,add_comm (l.length:ℝ)]
    exact add_le_add (run_norm _ _) ih

def length (B : Tile) := (Dots.row B.1 B.2.length .z).length

theorem test_abs (w : World) (B e) : |zTest w B e| ≤ length B := by
  unfold zTest
  apply le_trans (Complex.abs_re_le_norm _)
  rw [part,art,Matrix.mul_smul,ev_smul,norm_mul,
    show ‖twist B.2.length‖ = 1 by unfold twist; split <;> simp,one_mul,zz_run]
  exact draw_abs ..

theorem total_abs {α : Type} (l : List α) (x : α → ℝ) (f : α → ℕ)
    (h : ∀ a ∈ l, |x a| ≤ f a) : |Dots.total l x| ≤ Dots.total l f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [total_cons,total_cons,Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

def price (e : Equation) :=
  e.scale.natAbs * (e.terms.length * length (tile e.center))

theorem source_abs (w : World) (e) : |source e w| ≤ price e := by
  unfold source price
  split
  · rw [abs_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have ha := total_abs (e.terms.map Contact.edge) (zTest w (tile e.center))
      (fun _ => length (tile e.center)) (fun a _ => test_abs _ _ a)
    simpa [Dots.total,Function.comp_def,List.sum_replicate,List.map_const'] using ha
  rw [abs_zero]
  positivity

theorem correction_abs (w : World) (l) :
    |correction l w| ≤ Dots.total l price := total_abs _ _ _ fun a _ => source_abs w a

end XY.Square.Dots.Prism
