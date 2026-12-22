module

public import XXZ.WeldBulk

/-!
# Hard squares in a finite strip with an empty terminal column
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Blocks

abbrev Bar (w : ℕ) := Fin (w+1) → ℤ

abbrev Board (w h : ℕ) := Blocks.Tile (w+1) (h+2)

variable {w h : ℕ} {s t : Tape (Bar w)} {f : Trial (Bar w)}

def Binary (x : Bar w) := ∀ k, x k = 0 ∨ x k = 1

def Allowed (x : Bar w) := Binary x ∧ x (Fin.last w) = 0 ∧
  ∀ i j : Fin (w+1), i.val+1 = j.val → x i = 0 ∨ x j = 0

def Apart (x y : Bar w) := ∀ k, x k = 0 ∨ y k = 0

def Clean (s : Tape (Bar w)) := (∀ i, Allowed (s i)) ∧ ∀ i, Apart (s i) (s (i+1))

def Trial.Legal (f : Trial (Bar w)) := ∀ s ∈ f.live, Clean s

theorem clean_paste (hs : Clean s) (ht : Clean t) (ha : Short h s)
    (he : s h = t h) : Clean (bindRows h s t) := by
  constructor
  · intro i
    unfold bindRows
    split
    · exact hs.1 _
    split
    · exact ht.1 _
    rw [← ha (h+1) (by omega)]
    exact hs.1 _
  intro i k
  by_cases hi : i < h
  · simp only [bindRows,ite_eq_left hi.le,ite_eq_left (show i+1 ≤ h by omega)]
    exact hs.2 i k
  by_cases hj : i < 2*h
  · have h₀ : bindRows h s t i = t (2*h-i) := by
      rcases eq_or_lt_of_le (not_lt.mp hi) with rfl|h'
      · simp [bindRows,show 2*h-h=h by omega,he]
      simp [bindRows,h'.not_ge,hj.le]
    rw [h₀,show bindRows h s t (i+1) = t (2*h-(i+1)) by
        simp [bindRows,show ¬ i+1 ≤ h by omega,show i+1 ≤ 2*h by omega],
      show 2*h-i = 2*h-(i+1)+1 by omega]
    exact (ht.2 _ k).symm
  exact Or.inr (by rw [bind_short h s t (i+1) (by omega),Pi.zero_apply])

theorem join_cases {X : Type} [AddCommGroup X] {g : Trial X} {y : Tape X}
    (hg : g.Fits h) (hy : y ∈ (Trial.join hg).live) :
    ∃ s t, s ∈ g.live ∧ t ∈ g.live ∧ s h = t h ∧ bindRows h s t = y := by
  change y ∈ g.joined h at hy
  obtain ⟨⟨s,t⟩,hs,rfl⟩ := mem_image.mp hy
  obtain ⟨p,he⟩ := mem_filter.mp hs
  obtain ⟨h₁,h₂⟩ := mem_product.mp p
  exact ⟨s,t,h₁,h₂,he,rfl⟩

theorem Trial.join_legal (hf : f.Fits h) (hl : f.Legal) : (Trial.join hf).Legal := by
  intro u hu
  obtain ⟨s,t,h₁,h₂,he,rfl⟩ := join_cases hf hu
  exact clean_paste (hl _ h₁) (hl _ h₂) (hf _ h₁) he

def digit (z : Fin (w+1) → Bool) : Bar w := fun i => if z i then 1 else 0

def allRows (w : ℕ) := univ.image (digit (w := w))

theorem Trial.all_rows (hl : f.Legal) : f.Meets (allRows w) := by
  intro u hu i
  refine mem_image.mpr ⟨fun k => decide (u i k = 1),mem_univ _,?_⟩
  funext k
  rcases (hl u hu).1 i |>.1 k with a|a <;> simp [digit,a]

def look (h : ℕ) (s : Tape (Bar w)) : Config (Board w h) := fun p => decide (s p.2.val p.1 = 1)

theorem separates (hf : f.Fits h) (hl : f.Legal) : Set.InjOn (look (w := w) h) (f.live : Set (Tape (Bar w))) := by
  intro s hs t ht e
  funext i k
  by_cases hi : i ≤ h
  · have he := congrFun e (k,⟨i,by omega⟩)
    rcases ((hl s hs).1 i).1 k with a|a <;> rcases ((hl t ht).1 i).1 k with b|b <;>
      simp [look,a,b] at he ⊢
  rw [hf _ hs i (by omega),hf _ ht i (by omega)]

end XY.Square.Weld
