module

public import XXZ.BandsEqual

/-!
# Dihedral orbits of the spatial coefficients for a general energy filter
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Dots Pulse.Iso

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {i j : Site L} {a b : ℝ} {U V : Op (Site L)}
  {F : Cell → ℝ}

structure SquareSym (F : Cell → ℝ) : Prop where
  flip : ∀ i j, F (i,-j) = F (i,j)
  swap : ∀ i j, F (j,i) = F (i,j)

def rep (x : Cell) : Cell := (max |x.1| |x.2|,min |x.1| |x.2|)

theorem SquareSym.flip' (h : SquareSym F) (i j : ℤ) : F (-i,j) = F (i,j) := by
  rw [h.swap,h.flip,h.swap]

theorem SquareSym.reduce (h : SquareSym F) (i j : ℤ) : F (|i|,|j|) = F (i,j) := by
  by_cases hi : 0 ≤ i
  · rw [abs_of_nonneg hi]
    rcases abs_choice j with hj|hj <;> rw [hj]
    exact h.flip _ _
  rw [abs_of_neg (lt_of_not_ge hi),h.flip']
  rcases abs_choice j with hj|hj <;> rw [hj]
  exact h.flip _ _

theorem SquareSym.at_rep (h : SquareSym F) (x : Cell) : F (rep x) = F x := by
  obtain ⟨i,j⟩ := x
  unfold rep
  dsimp only
  rcases le_total |i| |j| with h'|h'
  · rw [max_eq_right h',min_eq_left h',h.swap,h.reduce]
  rw [max_eq_left h',min_eq_right h',h.reduce]

theorem coeff_sym (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (q : Bool) : SquareSym (coeff hg q f) := by
  have hc (x) : color L (project L x) = color L 0 * stagger x := by
    simpa only [zero_add] using color_project hl 0 x
  have hv : move (Network.reflect L) ψ = ψ := hg.involution ht _ (by
    intro i
    simp [Network.reflect_point]) (congrArg Complex.re ((Network.reflect_sym _ _ _ _).expectation _))
  constructor <;> intro i j
  · have he : Network.reflect L (project L (i,j)) = project L (i,-j) := by
      simp [project,Network.reflect_point]
    have hz : Network.reflect L 0 = 0 := by simp [Network.reflect_point]
    have hd := moved (Network.reflect_sym L) hv hg hr q 0 (project L (i,j)) (by
      rw [hz,he,hc,hc,show stagger (i,-j) = _ from flipY_sign (i,j)])
    rwa [hz,he] at hd
  · have he : exchangeAxes L (project L (i,j)) = project L (j,i) := rfl
    have hz : exchangeAxes L 0 = 0 := rfl
    exact moved (Network.exchange_sym L) (hg.axes ht) hg hr q 0 (project L (i,j)) (by
      rw [hz,he,hc,hc,show stagger (j,i) = _ from diag_sign (i,j)])

theorem across (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (q : Bool) (x y : Cell) :
    two hg q f (project L x) (project L (wall y)) =
      coeff hg q f (1+x.1+y.1,x.2-y.2) := by
  have he : project L x + project L (-(1+x.1+y.1),y.2-x.2) = project L (wall y) := by
    rw [← project_add]
    congr 1
    ext <;> simp only [Prod.fst_add,Prod.snd_add,wall] <;> ring
  rw [← he,displaced hl ht hg hr]
  have hs := coeff_sym hl ht hg hr q
  change coeff _ _ _ _ = _
  rw [hs.flip',← neg_sub x.2 y.2,hs.flip]

end XY.Square.Bands
