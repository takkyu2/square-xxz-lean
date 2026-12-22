module

public import XXZ.ColorLane

/-!
# Auditing the individual entries of a directional Gram block
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

open Spins

variable {b : Sector} {j k i : ℕ} {l v : Terms}

open Cohort

variable {D E : Index} {a a' : Report} {p q r : List Row} {u v : Row} {i j m n : ℕ}

def sticker (n : ℕ) (τ : Tickets D) (E : Index) (a : Report) (x y : ℕ × ℤ) (z : ℕ) :=
  let j := idOf z
  let k := exponent z
  let f := τ.data j
  let h := Nat.blt j τ.size && equals (targetPair x.1 y.1) (Prism.stripe D f) &&
    Nat.beq (idx (sumDegree x.1 y.1) (idOf f)) (slot (E k))
  let c := Int.mul (Int.mul (Int.mul x.2 y.2) (sgnPair x.1 y.1)) (signOf D f)
  testR h (stamp n k (mulR c a))

theorem sticker_ok {v : ℝ} (h : Owns n i a v) (τ : Tickets D) (E x y z) :
    Proves n i D E (sticker n τ E a x y z) (fun w => v * Prism.score w (ratio w) x y) := by
  apply Proves.test
  intro he
  simp only [Bool.and_eq_true,Nat.blt_eq,equals_iff,Nat.beq_eq] at he
  let j := idOf z
  let k := exponent z
  let f := τ.data j
  let c := Int.mul (Int.mul (Int.mul x.2 y.2) (sgnPair x.1 y.1)) (signOf D f)
  filter_upwards [pair_element x.1 y.1,ticket (τ.get he.1.1)] with w hw ht
  have hz := h.mul c (component D w ∘ E) k
  have hs : component D w (E k) =
      (ratio w)^sumDegree x.1 y.1 * Prism.face D w (idOf f) := by
    rw [component,show slot (E k) = _ from he.2.symm,at_idx]
  rw [Function.comp_apply,hs] at hz
  rw [Prism.score,hw,he.1.2,ht]
  change Means _ _ (_ * (_ * _ * (_ * _ * ((signOf D f:ℝ) * Prism.face D w (idOf f)))))
  rw [show v * ((x.2:ℝ)*y.2 * ((sgnPair x.1 y.1:ℝ) * (ratio w)^sumDegree x.1 y.1 * ((signOf D f:ℝ) * Prism.face D w (idOf f)))) =
      (c:ℝ) * v * ((ratio w)^sumDegree x.1 y.1 * Prism.face D w (idOf f)) by
       change _ = (((x.2*y.2*sgnPair x.1 y.1*signOf D f:ℤ):ℝ)*v*_ )
       push_cast
       ring]
  exact hz

def collect (n : ℕ) (τ : Tickets D) (E : Index) (a : Report) (x : ℕ × ℤ) (f : Index) :
    Terms → ℕ → Report
  | [],_ => blank
  | y::l,j =>
    bif skew (targetPair x.1 y.1) then collect n τ E a x f l j else
      sumR (sticker n τ E a x y (f j)) (collect n τ E a x f l (Nat.succ j))

theorem collect_ok {v : ℝ} (h : Owns n i a v) (τ : Tickets D) (E x f l j) :
    Proves n i D E (collect n τ E a x f l j)
      (fun w => v * Dots.total l (Prism.score w (ratio w) x)) := by
  induction l generalizing j with
  | nil => simpa [collect] using Proves.zero n i D E
  | cons y l ih =>
    rw [collect,cond_eq_ite]
    split
    · rename_i hs
      filter_upwards [ih j,skip hs] with w hw ht
      rw [total_cons,ht,zero_add]
      exact hw
    simp only [total_cons,mul_add]
    exact (sticker_ok h τ E x y (f j)).add (ih _)

end XY.Square.Dots.SpinForm
