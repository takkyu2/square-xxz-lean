module

public import XXZ.StrandCut

/-!
# Exponential suppression for a self-adjoint defect at the bottom of the spectrum
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

theorem Rules.shift (hr : Rules U H C δ) (E : ℝ) :
    Rules U (H-(E:ℂ) • 1) C δ := by
  refine { hr with field := fun A ha => ?_ }
  rw [ad_sub,ad_smul,show adOp A 1 = 0 by simp [adOp],smul_zero,sub_zero]
  exact hr.field _ ha

structure Base (H : Op X) (v : Wave X) : Prop where
  unit : mass v = 1
  herm : H.IsHermitian
  zero : H *ᵥ v = 0
  lower : ∀ w, 0 ≤ (ev w H).re

theorem Base.cost (hb : Base H v) (P : Op X) :
    (ev (P *ᵥ v) H).re ≤ ‖ev v (adOp Pᴴ (adOp P H))‖ := by
  have he := Tower.double hb.zero hb.herm P
  have h₁ := Complex.re_le_norm (ev v (-adOp Pᴴ (adOp P H)))
  rw [he,Complex.add_re] at h₁
  rw [← he] at h₁
  rw [show ev v (-adOp Pᴴ (adOp P H)) = -ev v (adOp Pᴴ (adOp P H)) by
    rw [← neg_one_smul ℂ (adOp _ _),ev_smul,neg_one_mul],norm_neg] at h₁
  exact (le_add_of_nonneg_right (hb.lower _)).trans h₁

theorem powered_cost (hr : Rules U H C δ) (hu : U.IsHermitian) (hg : Base H v)
    (hs : 0 ≤ r) (hq : 4*(N+4:ℝ)^2*δ ≤ r)
    (hm : n+1 ≤ N) (hb : Bounded U v r n) :
    (ev (U^(n+1) *ᵥ v) H).re ≤ 48*(N+4:ℝ)^2*δ*C*r^(n+n) := by
  have hd : Dressed U v r N n := dressed hr hs hq (by omega) hb
  have he := expectation hs hd (by omega) ((Run.power U (n+1)).double hr hu)
  refine (hg.cost _).trans (he.trans ?_)
  have h₁ : (n+1:ℝ) ≤ N+4 := by exact_mod_cast (show n+1 ≤ N+4 by omega)
  have ht := hr.price
  have hc := hr.nonneg
  apply le_trans (b:=48*(n+1:ℝ)^2*δ*C*r^(n+n))
  · exact le_of_eq (by ring)
  gcongr

def Action (U H : Op X) (r D : ℝ) :=
  ∀ w, mass (U *ᵥ w) ≤ r^2/2 * mass w + D*(ev w H).re

theorem repeat_bound (hr : Rules U H C δ) (hu : U.IsHermitian) (hg : Base H v)
    (hs : 0 ≤ r) (hq : 4*(N+4:ℝ)^2*δ ≤ r) (hd : 0 ≤ D)
    (hb : D*(48*(N+4:ℝ)^2*δ*C) ≤ r^4/2) (ha : Action U H r D)
    (hn : n ≤ N) : Bounded U v r n := by
  induction n with
  | zero =>
    intro j A hj hx
    rw [hj.eq_of_h hu,show j = 0 by omega,pow_zero,pow_zero,one_mulVec,len_unit hg.unit]
  | succ n ih =>
    have hh : Bounded U v r n := ih (by omega)
    intro j A hj hx
    rcases hx.eq_or_lt with h|h
    · subst j
      rw [hj.eq_of_h hu,pow_succ',← mulVec_mulVec]
      apply le_of_sq_le_sq _ (by positivity)
      rw [len_sq]
      have h₁ := hh (Run.power U n) le_rfl
      have h₂ := pow_le_pow_left₀ (len_nn _) h₁ 2
      rw [len_sq] at h₂
      apply (ha _).trans
      apply (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) (le_refl _)).trans
      cases n with
      | zero =>
        simp only [pow_zero,one_mulVec,← br_ev,hg.zero,br_zero,Complex.zero_re,mul_zero]
        norm_num
        nlinarith [sq_nonneg r]
      | succ n =>
        have hc : Bounded U v r n := fun hx ht => hh hx (by omega)
        have he := mul_le_mul_of_nonneg_left (powered_cost hr hu hg hs hq (by omega) hc) hd
        rw [← mul_assoc] at he
        have h₃ := he.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hs _))
        rw [pow_add r n n] at h₃
        rw [pow_succ r (n+1),pow_succ r n]
        linarith only [h₃]
    exact hh hj (by omega)

end XY.Square.Strand
