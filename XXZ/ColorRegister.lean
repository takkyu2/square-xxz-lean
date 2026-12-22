module

public import XXZ.ColorParts

/-!
# Reindexing arbitrary spin polynomials by simultaneous coefficient and word number
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D E : Index} {c e : ℤ} {A : Test} {l r z : Terms} {q : Bool} {k : ℕ}

open Atlas hiding Terms

variable {P Q : Pages} {s : Slice} {f : ℕ → ℝ}

def unroll (t : ℕ) : ℕ := idx (Nat.land t 7) (Nat.shiftRight t 3)

def normalized (m : ℕ) (l : Terms) (P : Pages) :=
  ∀ f, Readout m (f ∘ unroll) P (suma l f)

theorem normalized.add (h : normalized m l P) (g : normalized m r Q) :
    normalized m (l++r) (Atlas.join P Q) := by
  intro f
  rw [plus_sum]
  exact (h f).add (g f)

theorem normalized.mul (h : normalized m l P) (c : ℤ) :
    normalized m (prod c l) (Atlas.times c P) := by
  intro f
  rw [prod_sum]
  exact (h f).mul c

theorem normalized.zero (m) : normalized m [] (fun _ => blank) :=
  fun _ => ⟨fun _ => 0,fun _ _ => means_blank,by simp [suma]⟩

def compact (E a : Index) : Terms → ℕ → Report
  | [],_ => blank
  | x::l,i =>
    let j := a i
    sumR (testR (Nat.beq x.1 (unroll (E j))) (monomial j x.2)) (compact E a l (Nat.succ i))

theorem compact_ok (E a l i f) :
    Means ((f ∘ unroll) ∘ E) (compact E a l i) (suma l f) := by
  induction l generalizing i with
  | nil => exact means_blank
  | cons x l ih =>
    refine Means.add (Means.test ?_) (ih _)
    intro h
    have hz := means_mono (q:=(f ∘ unroll) ∘ E) (a i) x.2
    simp only [Function.comp_apply,← Nat.beq_eq.mp h] at hz
    exact hz

def report (m : ℕ) (s : Slice) (a : Index) (l : Terms) :=
  Atlas.agrees id m s Option.none (compact s.labels a l 0)

theorem report_ok {a} (h : report m s a l) : normalized m l (Atlas.spread s) := by
  intro f
  obtain ⟨x,hx,hr⟩ := file_read (f ∘ unroll) s m
  have hz := ((compact_ok s.labels a l 0 f).add (hx.mul (-1))).done h
  rwa [show suma l f = x by push_cast at hz; linarith]

theorem normalized.eq (ha : normalized m l P) (hb : normalized m r Q)
    (h : Verified (closed ∘ Atlas.join P (Atlas.times (-1) Q)) 0 m) (f) :
    suma l f = suma r f := by
  have he := ((ha f).add ((hb f).mul (-1))).done h
  push_cast at he
  linarith

end XY.Square.Dots.Prism
