module

public import XXZ.FilmSlab

/-!
# One end correction for any number of doublings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


theorem join_bound {F : Half I X} {G : Half I Y}
    {p q : I → ℝ} {c d : ℝ}
    (fc : Rayleigh F.core c) (gc : Rayleigh G.core d)
    (fp : ∀ i, NormBound (F.port i) (p i)) (gp : ∀ i, NormBound (G.port i) (q i)) :
    Rayleigh (Bath.join F G) (c + d - ∑ i, p i*q i) := by
  rw [Bath.join,sub_eq_add_neg,sub_eq_add_neg,← Finset.sum_neg_distrib,← Finset.sum_neg_distrib]
  apply ((fc.left Y).add (gc.right X)).add
  apply Rayleigh.sum
  intro i _
  rw [← tensor_lr]
  exact ((NormBound.mul ((fp i).left Y) ((gp i).right X))).upper

structure Controlled (p : I → ℝ) (B : Half I Y) : Prop where
  safe : Lower B B 0
  cost : Rayleigh B.core (-(45 * ∑ i, p i ^ 2))
  size : ∀ i, NormBound (B.port i) (22*p i)

theorem ends [NeZero n] {F : Half I X} {A B : Half I Y}
    {p : I → ℝ} {c : ℝ} (fc : Rayleigh (grow F n).core c)
    (fp : ∀ i, NormBound (F.port i) (p i)) (ha : Controlled p A) (hb : Controlled p B) :
    Rayleigh ((grow F n).strip A B) (c - 134 * ∑ i, p i ^ 2) := by
  have g (b : Bool) (i : I) : NormBound ((grow F n).port b i) (p i) :=
    atOne_bound (fp i) _
  have he := join_bound (F := (grow F n).half true) fc hb.cost (g true) hb.size
  refine (join_bound (G := (grow F n).cap B) ha.cost he ha.size
    (fun i => (g false i).left Y)).mono ?_
  simp only [show ∀ i, p i*(22*p i) = 22*(p i)^2 from fun i => by ring,
    show ∀ i, 22*p i*p i = 22*(p i)^2 from fun i => by ring,← Finset.mul_sum]
  linarith

theorem resize [NeZero n] [NeZero m] {F : Half I X} {c : ℝ} (e : n = m)
    (h : Rayleigh (grow F n).core c) : Rayleigh (grow F m).core c := by subst m; exact h

theorem iterate [NeZero n] {F : Half I X} {A B : Half I Y} {p : I → ℝ} {c : ℝ}
    (fp : ∀ i, NormBound (F.port i) (p i)) (ha : Controlled p A) (hb : Controlled p B)
    (hc : Rayleigh (grow F (n*2^k)).core (2^k*c+134 * ∑ i, p i ^ 2)) :
    Rayleigh ((grow F n).strip A B) c := by
  induction k generalizing n c A with
  | zero =>
    simp only [pow_zero,one_mul] at hc
    exact (ends (resize (show n*2^0 = n by simp) hc) fp ha hb).mono (d := c) (by linarith)
  | succ k ih =>
    apply grow_step F A B ha.safe
    apply ih hb
    have hz : n*2^(k+1) = (n+n)*2^k := by rw [pow_succ]; ring
    rw [pow_succ (2 : ℝ),show 2^k*2*c = (2:ℝ)^k*(2*c) by ring] at hc
    exact resize hz hc

end SquareBand.Film
