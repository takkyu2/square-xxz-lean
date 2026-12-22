module

public import XXZ.HarborIdle

/-!
# Many admissible slots make an empty interval unlikely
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

variable {T : Finset (Fin N)}

def emptyAt (m : Record L) (T : Finset (Fin N)) (u : Story L N) :=
  ∀ i ∈ T, u i ≠ some m

omit [NeZero N] in
theorem AllowedAt.other (h : AllowedAt E i m) (hi : i ∉ T) :
    AllowedAt (fun u => E u ∧ emptyAt m T u) i m := by
  have he (u : Story L N) (k : Record L) :
      emptyAt m T (change u i (some k)) ↔ emptyAt m T u := by
    have hv (j : Fin N) (hj : j ∈ T) := change_other (show j ≠ i from
      fun he => hi (he ▸ hj)) (u:=u) (some k)
    exact forall_congr' fun j => forall_congr' fun hj => by rw [hv j hj]
  exact ⟨fun u hu ht => ⟨h.1 u hu ht.1,(he u m).mpr ht.2⟩,
    fun u hu k ht => ⟨h.2 u hu k ht.1,(he u k).mp ht.2⟩⟩

theorem empty_bound (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
    (h : ∀ i ∈ T, AllowedAt E i m) :
    event (Crown.weight t K δ) (fun u => E u ∧ emptyAt m T u) ≤
      Real.exp (-(T.card*(δ*rate t K m/4))) * event (Crown.weight t K δ) E := by
  induction T using Finset.induction_on with
  | empty => simp [emptyAt]
  | @insert j S hj ih =>
    have hh := vacant ht hk hd hs ((h j (mem_insert_self ..)).other hj)
    have he : (fun u => E u ∧ emptyAt m (insert j S) u) =
        (fun u => (E u ∧ emptyAt m S u) ∧ u j ≠ some m) := by
      funext u
      simp only [emptyAt,forall_mem_insert]
      exact propext (by tauto)
    rw [he,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      neg_add,Real.exp_add,mul_comm (Real.exp _),mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (ih fun i hi => h i (mem_insert_of_mem hi))
      (Real.exp_pos _).le)

end XY.Square.Harbor
