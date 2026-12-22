module

public import XXZ.ColorMotion

/-!
# Simultaneous spin quarter turns on the two entries of the form
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

theorem rotate_keys (w : World) {U : Op (Site w.L)} (hu : Parallel (w:=w) U)
    (hx : ∀ i, act U (Dots.spin i .x) = Dots.spin i .y)
    (hy : ∀ i, act U (Dots.spin i .y) = -Dots.spin i .x) (l : Stroke Cell) :
    act U (run w l) = (-1:ℂ)^((l.map Prod.snd).count Dye.y) •
      run w (l.map (Prod.map id Prism.shade)) := by
  induction l with
  | nil => simp [run,hu.1.1.one]
  | cons a l ih =>
    rcases a with ⟨v,b⟩
    rw [run,hu.1.1.act_mul,ih]
    cases b <;> simp [ink,run,Prism.shade,hx,hy,hu.2,pow_succ]

theorem rotate_matrix (w : World) :
    ∃ U, Parallel (w:=w) U ∧ ∀ x, act U (matrix w x) = matrix w (quarter x) := by
  obtain ⟨U,hu,hx,hy,hz⟩ := turnXY w.L
  have he : Parallel (w:=w) U := ⟨hu,hz⟩
  refine ⟨_,he,fun x => ?_⟩
  simp only [matrix,act_smul,rotate_keys w he hx hy,quarter,List.length_map,signY,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_smul]
  rw [mul_right_comm]

theorem regular_quarter (w : World) (x y) :
    regular w (quarter x) (quarter y) = regular w x y := by
  obtain ⟨U,h,he⟩ := rotate_matrix w
  rw [regular,regular,pairVal,pairVal,← parallel_ev h ((matrix w x)ᴴ * _),
    h.1.1.act_mul,act_adj,he,he]

theorem gap_quarter (w : World) (x y) :
    pulse w (matrix w (quarter x)) (matrix w (quarter y)) =
      pulse w (matrix w x) (matrix w y) := by
  obtain ⟨U,h,he⟩ := rotate_matrix w
  rw [pulse,pulse,← parallel_ev h ((matrix w x)ᴴ * _),h.1.1.act_mul,
    act_adj,gen,gen,act_smul,adOp,adOp,act_sub,h.1.1.act_mul,h.1.1.act_mul,
    parallel_H h,he,he]

theorem sign_shift (f x) : signY (shift f x) = signY x := by
  simp [signY,shift,Function.comp_def,Prod.map_def]

theorem shift_quarter (f) : Function.Commute (shift f) quarter := by
  intro x
  simp [quarter,shift,signY,Function.comp_def,Prod.map_def]

theorem parity_quarter (x) : parity (quarter x) = parity x := by simp [parity,quarter]

theorem q_quarter (p : Style) (w : World) (x y) :
    Q p w (quarter x) (quarter y) = Q p w x y := by
  rw [Q,Q]
  cases p.flavor
  · exact regular_quarter ..
  · exact gap_quarter ..
  change reflected w (quarter x) (quarter y) = reflected w x y
  simp only [reflected,shift_quarter wall y,regular_quarter,convert,parity_quarter]

end XY.Square.Dots.SpinForm
