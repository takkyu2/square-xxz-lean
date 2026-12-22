module

public import XXZ.GaleChoose

/-!
# Construction of an admissible reserve for every fixed easy-axis coupling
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

variable {g Q H : ℕ} [NeZero B] [NeZero g] [NeZero Q] [NeZero H]

theorem make (hw : law t K δ L N Z) (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (ha : 0 ≤ a) (hb : 2 ≤ B) (hs : Settings K a B g Q) (hp : Sleet.Fits p n B)
    (h₁ : 1 ≤ (n:ℝ)*δ) (h₂ : (n:ℝ)*δ ≤ 2) (he : n=g*Q*H) :
    ∃ V : Deck p t K δ (power t K g Q) (room g Q) (totalWishes B g),
      Rare (Crown.weight t K δ) Z a (fun i u => ¬V.R i u) := by
  obtain ⟨f⟩ := hs.scheme hp
  have hh := hs.pitch h₁ h₂ he
  have hz : p.t.width=g*B*(Q*H) := by rw [hp.time,he];ring
  refine ⟨⟨program hz f, clear hz,?_,?_,?_,?_,?_⟩,
    clear_rare hw ht hk hd ha hp hz (by push_cast;linarith [hh.shorter]) hs.low⟩
  · exact fun _ _ hv => (used_info hv).1
  · intro j
    exact (cap_fee ht hk hd hp hz f j).trans (hh.pay (by linarith))
  · intro i j hn
    exact disjoint_left.mpr fun _ hi hj => hn ((used_info hi).2.symm.trans (used_info hj).2)
  · intro j u hu
    exact ⟨quantity hp hz f _,spaced_program hz f j,fun _ hv => ready hk hd hh.time hu hv⟩
  exact fun j u D hD hr hg => unite hp hb hr hD (program_fill hg)

end XY.Square.Gale
