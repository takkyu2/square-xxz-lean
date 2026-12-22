module

public import XXZ.SeedShift

/-!
# A dyadic bound for the variance of smeared fields down to the source scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Seed

open Finset Matrix Selection Pulse.Iso Three Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {u : Wave (Site q.L)} {f : Site q.L → ℝ}

theorem combine {X : Type} [Fintype X] {v w : Wave X}
    (hv : mass v ≤ a) (hb : a ≤ (br v w).re + b) : a ≤ mass w + 2*b := by
  have hi := mass_nonneg (v-w)
  rw [← Complex.ofReal_re (mass (v-w)),← br_self,br_sub,sub_br,sub_br,br_self,br_self,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,br_re_flip w v,Complex.ofReal_re,Complex.ofReal_re] at hi
  linarith only [hv,hb,hi]

theorem Cost.energy (hc : Cost q D C) (hq : PureField q) (hh : q.h ≤ 1)
    (hf : Smooth n f) : (ev (vector q f) q.H).re ≤ D*1/(n:ℝ)^2 := by
  have hd : 0 ≤ D := zero_le_one.trans hc.one
  obtain ⟨E,he,hg⟩ := hq
  rw [he,vector]
  apply (Near.bill hg (by rwa [abs_of_pos q.field]) _).trans
  apply (mul_le_mul_of_nonneg_right hc.bill (by positivity : 0 ≤ ∑ i, (f i)^2)).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hf.square hd

theorem Cost.base (hc : Cost q D C) (hq : PureField q) (hh : q.h ≤ 1) (hr : Zone t K)
    (hf : Smooth n f) (hs : 1 ≤ (n:ℝ)*q.h) (hn : 0 < n) :
    mass (vector q f) ≤ D/n := by
  have he := hc.energy hq hh hf
  have hz : br q.v (vector q f) = 0 := by
    simp only [vector,br_ev,Instrument.mode,ev_sum,ev_smul,W,← Upper.skew_eq,
      Upper.skew_ev q.real,mul_zero,sum_const_zero]
  obtain ⟨E,heq,hg⟩ := hq
  have hl := hg.gap hr.pos.le hr.bound q.field (vector q f)
  rw [hz,norm_zero,zero_pow (by decide : 2≠0),sub_zero,← heq] at hl
  have hu := (le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp (hl.trans he)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_right hs
    (mul_nonneg (mass_nonneg (vector q f)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)),hc.one]

theorem Cost.bound (hc : Cost q D C) (hq : PureField q) (hh : q.h ≤ 1) (hr : Zone t K)
    (hs : 1 ≤ (2:ℝ)^N*q.h) (hw : 2^N ≤ q.L) (hn : r ≤ N) :
    ∀ {f : Site q.L → ℝ}, Smooth (2^r) f → mass (vector q f) ≤ (16*C+D)/(2:ℝ)^r := by
  induction hn using Nat.decreasingInduction with
  | self =>
    intro f hf
    have he := hc.base hq hh hr hf (by push_cast; exact hs) (by positivity)
    push_cast at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith [hc.cost]) (by positivity))
  | of_succ r hn ih =>
    intro f hf
    let S := Tile.patch q.L (2^(r+1))
    have hm : 2^(r+1) ≤ q.L := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hw
    have hi := ih (convolve_smooth S (populated (by positivity) _) (diffuse hm) hf)
    have hb := hc.move zero_lt_one (hc.energy hq hh hf)
      (by rw [one_mul]; exact hf.square) (by positivity) (m:=2^(r+1)) (by positivity)
      (by rw [pow_succ,Nat.mul_comm])
    rw [br_self,Complex.ofReal_re] at hb
    have hu := (combine le_rfl hb).trans (add_le_add_left hi _)
    push_cast at hu
    apply hu.trans
    rw [pow_succ]
    field_simp
    linarith only [hc.one]

end XY.Square.Seed
