module

public import XXZ.CutPath

/-!
# Binary certificates for fast dual paths with no restriction to aligned boxes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cut

open Finset XY.Square.Tile SwapTail

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}

abbrev len (j : ℕ) := units fan j

def options (j : ℕ) (o : Point) :=
  let F := around o (len (j+1))
  (F ×ˢ F).filter (fun p => 6*len j < radius p.1 p.2)

def cert : ℕ → Point → Finset Leaves
  | 0, o => (around o 1).image (fun i => {i})
  | j+1, o => (options j o).biUnion fun p =>
      ((cert j p.1) ×ˢ (cert j p.2)).image (fun s => s.1 ∪ s.2)

theorem separate : (u,v) ∈ options j o ↔
    (radius o u ≤ len (j+1) ∧ radius o v ≤ len (j+1)) ∧ 6*len j < radius u v := by
  simp only [options,mem_filter,mem_product,inside]

theorem split (h : A ∈ cert (j+1) o) :
    ∃ u v B S, (u,v) ∈ options j o ∧ B ∈ cert j u ∧ S ∈ cert j v ∧ A = B ∪ S := by
  rw [cert] at h
  obtain ⟨⟨u,v⟩,hp,h⟩ := mem_biUnion.mp h
  obtain ⟨⟨B,S⟩,he,rfl⟩ := mem_image.mp h
  exact ⟨_,_,_,_,hp,(mem_product.mp he).1,(mem_product.mp he).2,rfl⟩

theorem enclosure (h : A ∈ cert j o) (hi : i ∈ A) : radius o i ≤ 2*len j := by
  induction j generalizing o A with
  | zero =>
    rw [cert] at h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [mem_singleton] at hi
    subst p
    exact (inside.mp hp).trans (by decide)
  | succ j ih =>
    obtain ⟨u,v,B,S,h₁,h₂,h₃,rfl⟩ := split h
    have hw : 2*len j ≤ len (j+1) := by
      rw [len,len,units,mul_comm 2]
      exact Nat.mul_le_mul_left _ (le_trans (by decide) (wide j))
    have hh := (separate.mp h₁).1
    rcases mem_union.mp hi with h|h
    · exact (tri ..).trans (Nat.add_le_add hh.1 ((ih h₂ h).trans hw) |>.trans_eq (two_mul _).symm)
    exact (tri ..).trans (Nat.add_le_add hh.2 ((ih h₃ h).trans hw) |>.trans_eq (two_mul _).symm)

theorem apart (h : (u,v) ∈ options j o) (ha : A ∈ cert j u) (hb : B ∈ cert j v)
    (x : Point) (hx : x ∈ A) (y : Point) (hy : y ∈ B) : Far (len j) x y := by
  have ht := (tri u x v).trans (Nat.add_le_add_left (tri x y v) _)
  have hu := enclosure ha hx
  have hv := enclosure hb hy
  rw [flip y v] at ht
  have hl := (separate.mp h).2
  have hs : len j < radius x y := by omega
  rw [← not_le,radius_le] at hs
  unfold Far
  omega

def Clear (P : Point → Prop) (j : ℕ) (o : Point) :=
  ∀ A ∈ cert j o, ∃ i ∈ A, P i

theorem Clear.fee (h : Clear P 0 o) : toll P o = 1 := by
  rw [toll,ite_eq_left]
  intro i hi
  obtain ⟨u,hu,hp⟩ := h {i} (by rw [cert]; exact mem_image.mpr ⟨i,hi,rfl⟩)
  rwa [mem_singleton.mp hu] at hp

theorem Clear.sparse (h : Clear P (j+1) o) (ha : (u,v) ∈ options j o) :
    Clear P j u ∨ Clear P j v := by
  by_contra! hn
  unfold Clear at hn
  push Not at hn
  obtain ⟨⟨A,hA,ha'⟩,B,hB,hb'⟩ := hn
  obtain ⟨i,hi,hp⟩ := h (A∪B) (by
    rw [cert]
    exact mem_biUnion.mpr ⟨(u,v),ha,mem_image.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,rfl⟩⟩)
  exact (mem_union.mp hi).elim (fun hi => ha' _ hi hp) (fun hi => hb' _ hi hp)

end XY.Square.Cut
