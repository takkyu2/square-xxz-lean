module

public import XXZ.BrookFlux

/-!
# Bounding the sum of absolute signed displacements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {A : Mark L N → Prop} {f : Mark L N → α}

theorem full_test (ho : 2 ∣ L+3) (δ : ℝ) (h : BandTest A f Q a) (ha : 0 ≤ a) :
    Yields A f ho a Q 0 δ (fun u => full ho u δ fun z => Q z.1 z.2) := by
  refine ⟨range_on ha h.bound h.rest,?_,fun u => ?_⟩
  · intro i e
    simp only [Pi.zero_apply,abs_zero]
    split <;> first | exact ha | exact le_rfl
  obtain ⟨v,hv,he⟩ := full_eq ho u δ Q
  dsimp only
  rw [he]
  exact take_charge ho u (frame_ok ho h) (fun i => Pier.linear ho (h.dimer i) _ _ _) hv

theorem charge (h : BandTest A f Q a)
    (hs : Sound ho (1/2) (1+d) β a N) (hd : 0 ≤ d) (hb : 0 < β) (ha : 0 ≤ a) :
    Sleet.Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (bill A f (dt N*β) a d) (fun u => full ho u (dt N*β) fun z => Q z.1 z.2) :=
  use_test hs hd hb (full_test ho _ h ha)

theorem full_scale (ho : 2 ∣ L+3) (u : Story L N) (δ : ℝ) (g : Mark L N → ℝ)
    (ha : 0 ≤ a) : full ho u δ (fun z => a*g z) = a*full ho u δ g := by
  rw [full,full,Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← abs_of_nonneg ha,← abs_mul,abs_of_nonneg ha]
  apply congrArg abs
  simp only [flux,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end XY.Square.Brook
