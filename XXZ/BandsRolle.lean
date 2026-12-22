module

public import XXZ.BandsWindow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Repeated Rolle theorem for a finite ordered set of interpolation nodes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

theorem many_roots (hf : ContDiff ℝ (n:ℕ) f) {z : Fin (n+1) → ℝ} (hz : StrictMono z)
    (he : ∀ i, f (z i) = 0) : ∃ x, iteratedDeriv n f x = 0 := by
  induction n generalizing f with
  | zero => exact ⟨z 0,by rw [iteratedDeriv_zero,he]⟩
  | succ n ih =>
    have hu (i : Fin (n+1)) :=
      exists_deriv_eq_zero (hz i.castSucc_lt_succ) hf.continuous.continuousOn
        ((he _).trans (he _).symm)
    choose y hy hd using hu
    have hmono : StrictMono y := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      exact (hy i.castSucc).2.trans (by rw [Fin.succ_castSucc]; exact (hy i.succ).1)
    rw [iteratedDeriv_succ']
    push_cast at hf
    exact ih hf.deriv' hmono hd

theorem roots_finite (hf : ContDiff ℝ (n:ℕ) f) {S : Finset ℝ} (hs : S.card = n+1)
    (he : ∀ x ∈ S, f x = 0) : ∃ x, iteratedDeriv n f x = 0 :=
  many_roots hf (S.orderEmbOfFin hs).strictMono fun i => he _ (S.orderEmbOfFin_mem hs i)

def knot (i : Tap) := (i.val:ℝ)/4

def remainder (x : ℝ) := x*(x-1/4)*(x-1/2)*(x-3/4)*(x-1)

theorem remainder_knot (i : Tap) : remainder (knot i) = 0 := by
  fin_cases i <;> norm_num [knot,remainder]

theorem roots_six (hf : ContDiff ℝ (5:ℕ) f) (he : ∀ i, f (knot i) = 0)
    (hx : remainder x ≠ 0) (hu : f x = 0) :
    ∃ t, iteratedDeriv 5 f t = 0 := by
  have hi : Function.Injective knot := by
    intro i j heq
    simp only [knot,div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0),Nat.cast_inj] at heq
    exact Fin.ext heq
  have hn : x ∉ univ.image knot := by
    intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hx (remainder_knot i)
  apply roots_finite hf (S:=insert x (univ.image knot))
  · rw [card_insert_of_notMem hn,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  intro y hy
  rcases mem_insert.mp hy with rfl|h
  · exact hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact he i

end XY.Square.Bands
