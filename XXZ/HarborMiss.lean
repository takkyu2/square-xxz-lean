module

public import XXZ.HarborUse

/-!
# A uniform chance of satisfying all windows in a single cell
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

variable {P : ListOf L N} {M : ℕ}

def feasible (t K δ a : ℝ) (v : Story L N) (M : ℕ) (P : ListOf L N) :=
  P.card ≤ M ∧ spaced P ∧ ∀ d ∈ P, enough t K δ a v d

theorem miss_bound (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
    (ha : 0 < a) (hf : feasible t K δ a v M P) (h : allow v E P) :
    event (Crown.weight t K δ) (fun u => E u ∧ ¬good P u) ≤
      Real.exp (-(gain a^M)) * event (Crown.weight t K δ) E := by
  let W := Crown.weight t K δ (L:=L) (n:=N)
  have hw (u : Story L N) : 0 ≤ W u := (Crown.weight_pos ht hk hd u).le
  have he : event W (fun u => E u ∧ ¬good P u) + event W (fun u => E u ∧ good P u) =
      event W E := by
    simp only [event,← sum_add_distrib]
    exact sum_congr rfl fun u _ => by by_cases hn : good P u <;> simp [hn]
  have hh := pow_le_pow_of_le_one (gain_pos ha).le (gain_lt a).le hf.1
  have hv := (mul_le_mul_of_nonneg_right hh (mass_nn hw E)).trans
    (visits ht hk hd hs ha hf.2.2 hf.2.1 h)
  have hr := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(gain a^M))) (mass_nn hw E)
  unfold W at *
  linarith only [he,hv,hr]

end XY.Square.Harbor
