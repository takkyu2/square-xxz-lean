module

public import XXZ.BandsHarmonic

/-!
# Exact dihedral inverse for every even moment and temporal frequency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}

def harmonicAt (p : Site L) (z : Cell) := basis z (rawCoord p.1) (rawCoord p.2)

theorem real_tone_product (p : Site L) (i j : ℤ) :
    harm i (rawCoord p.1) * harm j (rawCoord p.2) =
      ((tone p (project L (i,j))).re + (tone p (project L (i,-j))).re)/2 := by
  let u := i • step false
  let v := j • step true
  have ha : project L (i,j) = project L u + project L v := by
    rw [← project_add]
    congr 1
    ext <;> simp [u,v,step]
  have hb : project L (i,-j) = project L u - project L v := by
    symm
    apply sub_eq_iff_eq_add.mpr
    rw [← project_add]
    congr 1
    ext <;> simp [u,v,step]
  rw [show harm i (rawCoord p.1) = (tone p (project L u)).re from harm_tone p false i,
    show harm j (rawCoord p.2) = (tone p (project L v)).re from harm_tone p true j,
    ha,hb,tone_add,tone_sub,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem harmonic_expand (p : Site L) (i j : ℤ) :
    harmonicAt p (i,j) =
      ((tone p (project L (i,j))).re + (tone p (project L (i,-j))).re +
      (tone p (project L (j,i))).re + (tone p (project L (j,-i))).re)/4 := by
  simp only [harmonicAt,basis,real_tone_product]
  ring

theorem harmonic_invert (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (a : ℝ) (z : Cell) :
    ∑ p, harmonicAt p z * blended hg a p f = volume L * spatial hg a f z := by
  obtain ⟨i,j⟩ := z
  have h := spatial_sym hl ht hg hr a
  simp only [harmonic_expand,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,
    spatial_invert hl ht hg hr,h.flip,h.swap i j]
  ring

theorem transform (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (a : ℝ) (F : Finset Cell) (v : Cell → ℝ) :
    ∑ p, (∑ z ∈ F, v z * harmonicAt p z) * blended hg a p f =
      volume L * ∑ z ∈ F, v z * spatial hg a f z := by
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun z _ => by
    simp only [mul_assoc,← mul_sum,harmonic_invert hl ht hg hr]
    ring

end XY.Square.Bands
