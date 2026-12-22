module

public import XXZ.DotsWords

/-!
# Covariance of homogeneous Pauli strings and dot products
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {x y : Cell} {f : Cell → Cell}

open Dye

def charge : Tint → Bool
  | [] => false
  | a::u => if a = z then charge u else !(charge u)

def factor (s : ℝ) (b : Bool) : ℂ := if b then s else 1

theorem factor_sq (hs : g * g = 1) (b) : factor g b * factor g b = 1 := by
  cases b <;> simp [factor,← Complex.ofReal_mul,hs]

theorem factor_conj (g b) : conj (factor g b) = factor g b := by
  cases b <;> simp [factor]

structure Lift (w : World) (f : Cell → Cell) (e : Equiv.Perm (Site w.L)) (g : ℝ) : Prop where
  fixed : move e w.ψ = w.ψ
  image : ∀ x, e (point w x) = point w (f x)
  unit : g*g = 1
  gauge : ∀ x, stagger (f x) = g * stagger x

theorem Motion.lift (h : Motion w f) : ∃ e g, Lift w f e g := by
  obtain ⟨⟨e,he,hi⟩,g,hg,hg'⟩ := h
  exact ⟨e,g,he,hi,hg,hg'⟩

variable {e : Equiv.Perm (Site w.L)}

theorem Lift.ink_move (h : Lift w f e g) (x a) :
    MovesOp e (ink w x a) (factor g (a != z) • ink w (f x) a) := by
  have he (b) : MovesOp e (ladder (point w x) b) (ladder (point w (f x)) b) := by
    simpa [h.image] using MovesOp.word e [(point w x,b)]
  have hc : (g:ℂ) * color w.L (point w (f x)) = color w.L (point w x) := by
    rw [← Complex.ofReal_mul,paint,paint,h.gauge,mul_left_comm g,← mul_assoc g,h.unit,one_mul]
  cases a
  · simp only [ink,spin,sx,factor,show (Dye.x != z) = true from rfl,ite_true,smul_smul,hc]
    exact .smul _ ((he _).add (he _))
  · change MovesOp e _ ((g:ℂ) • (Complex.I • ((color w.L (point w (f x)) : ℂ) • sy (point w (f x)))))
    rw [smul_comm (g:ℂ),smul_smul (g:ℂ),hc]
    exact .smul _ (.smul _ ((he _).sub (he _)))
  · rw [show factor g (Dye.z != z) = 1 from rfl,one_smul]
    exact ((he _).mul (he _)).sub ((he _).mul (he _))

theorem Lift.run_move (h : Lift w f e g) (u : Stroke Cell) :
    MovesOp e (run w u) (factor g (charge (u.map Prod.snd)) •
      run w (u.map (Prod.map f id))) := by
  induction u with
  | nil => simp only [List.map_nil,charge,run,factor,Bool.false_eq_true,ite_false,one_smul]; exact .one e
  | cons k u ih =>
    have hm := (h.ink_move k.1 k.2).mul ih
    have hf : factor g (k.2 != z) * factor g (charge (u.map Prod.snd)) =
        factor g (charge (k.2::u.map Prod.snd)) := by
      cases k.2 <;> cases hq : charge (u.map Prod.snd) <;>
        simp [charge,hq,factor,← Complex.ofReal_mul,h.unit]
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hf] at hm
    exact hm

theorem Lift.link_move (h : Lift w f e g) (x y) :
    MovesOp e (link w x y) (link w (f x) (f y)) := by
  have hu (a) : MovesOp e (ink w x a * ink w y a) (ink w (f x) a * ink w (f y) a) := by
    have hh := (h.ink_move x a).mul (h.ink_move y a)
    rwa [Matrix.smul_mul,Matrix.mul_smul,smul_smul,factor_sq h.unit,one_smul] at hh
  exact ((hu Dye.x).add (hu Dye.y)).add (hu z)

theorem Motion.link_ev (h : Motion w f) (x y) :
    ev w.ψ (link w (f x) (f y)) = ev w.ψ (link w x y) := by
  obtain ⟨e,g,hh⟩ := h.lift
  simpa only [hh.fixed] using (hh.link_move x y).expectation w.ψ

end XY.Square.Dots
