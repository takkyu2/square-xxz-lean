module

public import XXZ.GalePrice

/-!
# Joint large deviations for deterministic local record counts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def law (t K δ : ℝ) (L N : ℕ) [NeZero N] (Z : ℝ) :=
  ∑ u : Story L N, Crown.weight t K δ u ≤ Z

theorem law.nn (hw : law t K δ L N Z) (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) :
    0 ≤ Z := (sum_nonneg (s:=univ) fun u _ => (Crown.weight_pos ht hk hd u).le).trans hw

theorem random (hw : law t K δ L N Z) (ht : 0 < t) (hk : 2*t < K)
    (hd : 0 < δ) (D : MeshSet L N) (hs : 0 ≤ s) :
    Cost (Crown.weight t K δ) Z (2*(Real.exp s-1) * intensity t K δ D)
      (fun u => s*Crown.hits D u) := by
  have hh := Crown.mgf ht hk hd D s hs
  simp only [Crown.total,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)

theorem family (hw : law t K δ L N Z) (ht : 0 < t) (hk : 2*t < K)
    (hd : 0 < δ) (hs : 0 ≤ s) {x : I → p.Blocks} (hv : Dawn.Separate p x)
    (T : I → Times N) (hh : ∀ j, inside p (x j) (T j))
    (hc : ∀ j, 2*(Real.exp s-1) * intensity t K δ (watch p (x j) (T j)) ≤ C) (r : ℝ) :
    event (Crown.weight t K δ)
      (fun u => ∀ j, r ≤ Crown.hits (watch p (x j) (T j)) u) ≤
      Z * Real.exp ((Fintype.card I:ℝ)*(C-s*r)) := by
  have he := watches hv hh
  have hp := random hw ht hk hd (join fun j => watch p (x j) (T j)) hs
  have ht' : ∀ u : Story L N, 0 ≤ Crown.weight t K δ u :=
    fun u => (Crown.weight_pos ht hk hd u).le
  have hi := sum_le_sum (s:=univ) (fun i _ => hc i)
  rw [← Finset.mul_sum,← add_intensity _ _ _ he,sum_const,card_univ,nsmul_eq_mul] at hi
  rw [mul_sub,mul_left_comm _ s r]
  refine (hp.raise (hw.nn ht hk hd) hi).tail ht' _ fun u hu => ?_
  rw [add_hits u he]
  apply mul_le_mul_of_nonneg_left _ hs
  simpa using sum_le_sum (s:=univ) fun j _ => hu j

end XY.Square.Gale
