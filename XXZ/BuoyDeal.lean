module

public import XXZ.BuoyLedger

/-!
# A decoding inequality for one input and all its subsets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Buoy

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {Y : ∀ v : Story L N, Finset (Finset (Brook.Loop v))}

variable [NeZero H] [NeZero z]

def pays (R : Decoder p) (h : p.t.width=z*H) (M : Board L N) (a c : ℝ)
    (S : Finset p.Blocks) (w : Fin z) (I : Finset M.p.Blocks) :=
  ∀ (u : Story L N) (T : Finset (Brook.Loop u)), Sail.Room M u T I →
    ∀ A ⊆ choices h M c u (pool M u T I) S w, ∃ E : Story L N → Prop,
      M.weight u * (a*M.d)^A.card ≤ event M.weight E ∧
      ∀ v, E v → ∃ T', Possible M u T v T' ∧ R v T' = (u,A)

def deal (h : p.t.width=z*H) (M : Board L N) (a c : ℝ) :=
  ∀ (S : Finset p.Blocks), Dawn.free p S → ∀ (w : Fin z) (I : Finset M.p.Blocks),
    ∃ R : Decoder p, pays R h M a c S w I

theorem row {R : Decoder p} {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)}
    (hh : pays R h M a c S w I) (hu : Sail.Room M u T I)
    (hy : ∀ v T', Possible M u T v T' → T' ∈ Y v)
    (ha : 0 < a) (hb : a ≤ 1) (hd : M.d ≤ 1) :
    M.weight u * Real.exp
      (a/2*M.d*(choices h M c u (pool M u T I) S w).card) ≤
        ∑ A, ledger M R Y (u,A) := by
  refine (mul_le_mul_of_nonneg_left (expand _ ha hb M.scene.hd hd) (M.hw u)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (choices h M c u (pool M u T I) S w).powerset) (fun _ _ _ => nonneg ..))
  refine sum_le_sum fun A hA => ?_
  obtain ⟨E,he,hv⟩ := hh u T hu A (mem_powerset.mp hA)
  refine he.trans (cover R M ?_)
  intro v hf
  obtain ⟨T',hp,hr⟩ := hv v hf
  exact ⟨T',hy v T' hp,hr⟩

end XY.Square.Buoy
