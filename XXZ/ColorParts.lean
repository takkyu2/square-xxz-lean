module

public import XXZ.ColorDebit

/-!
# Linear combinations with independent streams for the six polynomial coefficients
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

open Atlas

variable {P Q : Pages} {s : Slice} {f : ℕ → ℝ}

def each (f : ℕ → ℝ) (k : ℕ) := fun j => f (512*k+j)

def Readout (m : ℕ) (f : ℕ → ℝ) (a : Pages) (x : ℝ) :=
  ∃ g : ℕ → ℝ, (∀ k < m, Means (each f k) (a k) (g k)) ∧ ∑ k ∈ range m, g k = x

variable {a b : ℝ}

theorem Readout.add (h : Readout m f P a) (g : Readout m f Q b) :
    Readout m f (Atlas.join P Q) (a+b) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨fun k => u k+v k,fun k hk => (hu k hk).add (hv k hk),sum_add_distrib⟩

theorem Readout.mul (h : Readout m f P a) (c : ℤ) :
    Readout m f (Atlas.times c P) (c*a) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨fun k => c*u k,fun k hk => (hu k hk).mul c,(mul_sum ..).symm⟩

theorem Readout.done (h : Readout m f P a) (hc : Verified (closed ∘ P) 0 m) :
    a = 0 := by
  obtain ⟨u,hu,rfl⟩ := h
  exact sum_eq_zero (fun k hk => (hu k (mem_range.mp hk)).done
    (hc k (Nat.zero_le k) (by simpa using mem_range.mp hk)))

theorem sliced (f : ℕ → ℝ) (s : Slice) (k j : ℕ) :
    ∃ x, Means (f ∘ s.labels) (localLine id s Option.none k j) x ∧
      Means (each f k) (wideLine s k j) x := by
  induction j with
  | zero => exact ⟨0,means_blank,means_blank⟩
  | succ j ih =>
    obtain ⟨x,hx,hx'⟩ := ih
    let t := Nat.add (s.offset k) j
    let e := Nat.land (s.labels t) 511
    refine ⟨_,Means.add (Means.test ?_) hx,(means_mono e (s.terms t)).add hx'⟩
    intro h
    have he : s.labels t = 512*k+e := above_ok (s:=s) (D:=id) (E:=Option.none) (k:=k) (i:=t) h
    have hh := means_mono (q:=f ∘ s.labels) t (s.terms t)
    rw [Function.comp_apply,he] at hh
    exact hh

theorem file_read (f : ℕ → ℝ) (s : Slice) (m) :
    ∃ x, Means (f ∘ s.labels) (gathered id s Option.none m) x ∧
      Readout m f (Atlas.spread s) x := by
  choose v hv hw using fun k => sliced f s k (Atlas.span s k)
  refine ⟨_,?_,v,fun k _ => hw k,rfl⟩
  induction m with
  | zero => rw [sum_range_zero]; exact means_blank
  | succ k ih =>
    rw [sum_range_succ,add_comm (∑ i ∈ range k, _)]
    exact (hv k).add ih

end XY.Square.Dots.Prism
