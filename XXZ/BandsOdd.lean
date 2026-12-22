module

public import XXZ.BandsChain

/-!
# The exact odd spectral polynomial on every sufficiently large torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open SwapTail

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {n m : ℕ} {x y z i j : Site L} {A B : Op (Site L)}

def disc (n : ℕ) :=
  let I := Finset.Icc (-(n:ℤ)) n
  (I ×ˢ I).filter fun x => SwapTail.count x ≤ n

theorem mem_disc {z : Cell} : z ∈ disc n ↔ SwapTail.count z ≤ n := by
  unfold disc
  dsimp only
  rw [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  unfold SwapTail.count
  omega

def modeCost (hg : Ground t K (2*K) L ψ) (q : Bool) (x : Cell) (n : ℕ) :=
  coeff hg q (fun e => e^n) x

theorem odd_expansion (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (q : Bool) (ho : Odd n) (hi : Function.Injective (project L ∘ inPatch (disc n)))
    (p : Site L) :
    spectrum hg q p (fun e => e^n) =
      ∑ x ∈ disc n, (tone p (project L x)).re * modeCost hg q x n := by
  have h : Set.InjOn (project L) ↑(disc n) :=
    fun i hi' j hj' hEq => congrArg Subtype.val (hi (a₁:=⟨i,hi'⟩) (a₂:=⟨j,hj'⟩) hEq)
  rw [fourier hl ht hg (power n)]
  let F := fun y : Site L => (tone p y).re * two hg q (fun e => e^n) 0 y
  have he : ∑ y ∈ (disc n).image (project L), F y = ∑ y, F y := by
    apply sum_subset (subset_univ _)
    intro y _ hy
    have hne : ¬Close n 0 y := by
      rintro ⟨z,hz,rfl⟩
      rw [zero_add] at hy
      exact hy (mem_image.mpr ⟨z,mem_disc.mpr hz,rfl⟩)
    exact mul_eq_zero_of_right _ (odd_zero hg q ho hne)
  rw [sum_image h] at he
  exact he.symm

def mixedCost (hg : Ground t K (2*K) L ψ) (a : ℝ) (x : Cell) (n : ℕ) :=
  (1-a)*modeCost hg false x n + a*modeCost hg true x n

theorem blended_expansion (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (a : ℝ) (ho : Odd n) (hi : Function.Injective (project L ∘ inPatch (disc n)))
    (p : Site L) :
    blended hg a p (fun e => e^n) =
      ∑ x ∈ disc n, (tone p (project L x)).re * mixedCost hg a x n := by
  simp only [blended,mix_apply,odd_expansion hl ht hg _ ho hi,mul_sum,← sum_add_distrib,mixedCost]
  exact sum_congr rfl fun _ _ => by ring

end XY.Square.Bands
