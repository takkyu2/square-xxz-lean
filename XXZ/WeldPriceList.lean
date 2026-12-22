module

public import XXZ.WeldWage

/-!
# Length-independent prices on horizontal and vertical boundary moves
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Bundle

variable (p : Bundle α I)

open XY.Square.Weld.Frame

variable (b : α → ℕ → ℤ)

/-- Price supported on one row of a fixed finite window, before dividing by the strip norm. -/
def Cell (k : ℕ) (u w : Tape (Bar (n+1))) (z : Rail ℤ n) (e : ℝ) : Prop :=
  ∃ (C J : Type) (_ic : Fintype C) (_ij : Fintype J) (_dj : DecidableEq J)
    (a : C × J → Rail α n) (v : J → Bool) (s : Rail α n) (q : Rail ℤ n) (D E : Moves J)
    (t σ r : ℝ) (K : Mat J),
    Function.Injective a ∧ Keeps a ∧ Frame.Local b a s v k u D ∧ Frame.Local b a s v k w E ∧
    rowAt b k s = z ∧ (∀ i, z i + u k i.castSucc = q i) ∧
    0 < t ∧ 0 < σ ∧ Kᴴ = -K ∧
    e ≤ fee σ r (weigh t (p.upper b k z) (p.upper b k q))
      (p.localSum a) D.op E.op (priceInv v t) K

def Boundary (k : ℕ) (u w : Tape (Bar (n+1))) (e : ℝ) : Prop :=
  ∃ (Z : Finset (Rail ℤ n)) (A : Rail ℤ n → ℝ),
    (∀ z ∈ Z, p.Cell b k u w z (A z)) ∧ e ≤ ∑ z ∈ Z, A z

theorem prices {T : Type} {k} {u w : Tape (Bar (n+1))} {e : ℝ} {D : Finset T}
    {z : T → Rail ℤ n} {A : T → ℝ} (hz : Set.InjOn z D)
    (h : ∀ i ∈ D, p.Cell b k u w (z i) (A i)) (ha : e ≤ ∑ i ∈ D, A i) :
    p.Boundary b k u w e := by
  let B := fun x => ∑ i ∈ D, if z i = x then A i else 0
  have hb : ∀ i ∈ D, B (z i) = A i := by
    intro i hi
    unfold B
    rw [sum_eq_single_of_mem i hi (fun j hj hne =>
      ite_eq_right (mt (hz hj hi) hne)),ite_eq_left rfl]
  refine ⟨D.image z,B,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [hb i hi]
    exact h i hi
  rw [sum_image hz,sum_congr rfl hb]
  exact ha

variable (g : p.Ready) (hb : ∀ x i, b x i = 0 ∨ b x i = 1)

include hb in
theorem earn_boundary {N l : ℕ} (hl : l+n ≤ N) {k}
    {u w : Tape (Bar (n+1))} {U W : Tape (Bar (N+1))} {e : ℝ}
    (h : p.Boundary b k u w e) (hu : Translates l u U) (hw : Translates l w W)
    (hs : U k = W k) :
    e ≤ p.Z * (2 * ∑ x ∈ allRows (N+1), (p.strip g b N).cross k x U W) := by
  obtain ⟨F⟩ := exists_frame (p.repaired g) hl
  obtain ⟨Z,A,ha,he⟩ := h
  refine he.trans (p.add_classes b g hl Z id (fun _ _ _ _ e => e) A k U W ?_)
  intro z hz
  obtain ⟨C,J,ic,ij,dj,a,v,s,q,D,E,t,σ,r,K,hi,hc,hd,hw',rfl,hq,ht,hσ,hk,hv⟩ := ha z hz
  exact hv.trans (p.seam b g F hb hi hc hd hw' hu hw hs q hq ht hσ hk r)

end Bundle

end XY.Square.Weld
