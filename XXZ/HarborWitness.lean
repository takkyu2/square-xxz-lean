module

public import XXZ.HarborDivide

/-!
# An exponential penalty for avoiding the reserved connections
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

variable {f : Story L N → Mask L N}

theorem retained (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (hf : ∀ u, weak (f u)) (hp : ∀ u, fee t K δ (f u) ≤ s) (F : Story L N → Prop) :
    event (Crown.weight t K δ) (fun u => F (base f u)) ≤
      Real.exp s * event (Crown.weight t K δ) F := by
  apply shift (fun x => (Crown.weight_pos ht hk hd x).le)
  intro v _
  simp only [base_iff hf]
  exact (rub_at ht hk hd v _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (hp _)) (Crown.weight_pos ht hk hd _).le)

def Witness (t K δ a s : ℝ) (M : ℕ) (v : Story L N) (D : Mask L N) (E : Story L N → Prop) :=
  ∃ (I : Type) (S : Finset I) (P : I → ListOf L N), s/2 ≤ S.card ∧
    (∀ i ∈ S, feasible t K δ a v M (P i)) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (used (P i)) (used (P j))) ∧
    (∀ i ∈ S, used (P i) ⊆ D) ∧
    ∀ u, rub D u = v → E u → ∀ i ∈ S, ¬good (P i) u

theorem Witness.bound {D : Mask L N} {M : ℕ} (hw : Witness t K δ a s M v D E)
    (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L) (ha : 0 < a) :
    event (Crown.weight t K δ) (fun u => rub D u = v ∧ E u) ≤
      Real.exp (-(gain a^M * (s/2))) *
      event (Crown.weight t K δ) (fun u => rub D u = v) := by
  obtain ⟨I,S,P,hh,hp,hr,hg,he⟩ := hw
  have hx (u : Story L N) := (Crown.weight_pos ht hk hd u).le
  have hi := all_fail ht hk hd hs ha hp hr (fun i hi => allow_rub (v:=v) (hg i hi))
  refine (event_mono hx (q:=fun u => rub D u = v ∧ ∀ i ∈ S, ¬good (P i) u) (fun u hu => ⟨hu.1,he u hu.1 hu.2⟩)).trans (hi.trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hh (pow_nonneg (gain_pos ha).le _)))) (mass_nn hx _)

end XY.Square.Harbor
