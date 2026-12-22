module

public import XXZ.DotsSpins

/-!
# A reflection pair of operators and the positive ground representative
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}

open Mirror
open scoped ComplexOrder

section

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {F G A B : Op X}

def Twins (d : Cut X I) (F G : Op X) : Prop :=
  ∃ P, d.Acting F P 1 ∧ d.Acting G 1 P

theorem Twins.one (d : Cut X I) : Twins d 1 1 :=
  ⟨1,by intro v; simp,by intro v; simp⟩

theorem Twins.zero (d : Cut X I) : Twins d 0 0 := by
  have hz : d.pack 0 = 0 := rfl
  exact ⟨0,by intro v; simp [hz],by intro v; simp [hz]⟩

theorem Twins.add (h : Twins d F G) (k : Twins d A B) : Twins d (F+A) (G+B) := by
  obtain ⟨P,hp,hq⟩ := h
  obtain ⟨Q,hr,hs⟩ := k
  have he (u v) : d.pack (u+v) = d.pack u + d.pack v := rfl
  exact ⟨P+Q,by intro v; rw [add_mulVec,he,hp,hr,add_mul,add_mul],
    by intro v; rw [add_mulVec,he,hq,hs,conjTranspose_add,mul_add]⟩

theorem Twins.smul (h : Twins d F G) (z : ℂ) : Twins d (z • F) (conj z • G) := by
  obtain ⟨P,hp,hq⟩ := h
  have he (a : ℂ) (u) : d.pack (a • u) = a • d.pack u := rfl
  exact ⟨z • P,by intro v; rw [smul_mulVec,he,hp,Matrix.smul_mul,Matrix.smul_mul],
    by intro v; rw [smul_mulVec,he,hq,conjTranspose_smul,Complex.star_def,Matrix.mul_smul]⟩

theorem Twins.sub (h : Twins d F G) (k : Twins d A B) : Twins d (F-A) (G-B) := by
  simpa only [map_neg,map_one,neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

theorem Twins.mul (h : Twins d F G) (k : Twins d A B) : Twins d (F*A) (G*B) := by
  obtain ⟨P,hp,hq⟩ := h
  obtain ⟨Q,hr,hs⟩ := k
  exact ⟨P*Q,by simpa only [one_mul] using hp.mul hr,by simpa only [one_mul] using hq.mul hs⟩

theorem Twins.pos (h : Twins d F G) {v : Wave X} (hv : (d.pack v).PosSemidef) :
    0 ≤ (ev v (F*G)).re := by
  obtain ⟨P,hp,hq⟩ := h
  rw [(hp.mul hq).ev,mul_one,one_mul]
  exact reflected_nonneg hv _

theorem Twins.bits (d : Cut X I) (i : I) (a : Bool) :
    Twins d (ladder (d.l i) a) (ladder (d.r i) (!a)) :=
  ⟨_,d.act_l i a,by simpa using d.act_r i (!a)⟩

end

theorem twins_spin {I : Type} [Fintype I] {d : Cut (Site L) I} {k : I}
    (hc : color L (d.r k) = -color L (d.l k)) (a : Dye) :
    Twins d (spin (d.l k) a) (-spin (d.r k) a) := by
  have hx := Twins.bits d k false
  have hy := Twins.bits d k true
  cases a
  · simpa [spin,sx,hc,add_comm] using (hx.add hy).smul (color L (d.l k))
  · have hu := ((hx.sub hy).smul (color L (d.l k))).smul Complex.I
    rw [Bool.not_false,Bool.not_true,← neg_sub (ladder (d.r k) false)] at hu
    simpa only [spin,sy,Bool.not_false,Bool.not_true,hc,Complex.ofReal_neg,neg_smul,
      smul_neg,neg_neg,Complex.conj_ofReal,Complex.conj_I] using hu
  · simpa only [spin,sz,hop,Bool.not_true,Bool.not_false,neg_sub] using
      (hy.mul hx).sub (hx.mul hy)

theorem choose (ht : 0 < t) (hl : Even (L+3)) :
    ∃ ψ, Ground t (2*t) (2*(2*t)) L ψ ∧ ((line hl false 0).pack ψ).PosSemidef := by
  obtain ⟨v,hv⟩ := exists_ground t (2*t) (2*(2*t)) L
  let d := line hl false (0 : Site L)
  have hg := first_ground hl ht.le (by positivity) hv.toField false 0
  refine ⟨d.first v,⟨hg.unit,?_⟩,by rw [Cut.pack_first]; exact left_pos _⟩
  intro u hu
  have he := congrArg Complex.re hg.ev_zero
  have hb := hg.lower u
  rw [gap_zero_field,ev_shifted,hg.unit,mul_one,Complex.zero_re,sub_eq_zero] at he
  rw [gap_zero_field,ev_shifted,hu,mul_one] at hb
  exact he.le.trans (sub_nonneg.mp hb)

end XY.Square.Dots
