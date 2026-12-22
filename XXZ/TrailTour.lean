module

public import XXZ.IceLocal

/-!
# A closed traversal for an expanding connected set
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tracks

open Finset Facet

variable {I J X : Type}
  {g : I → J → I} {i j x y : I} {S A B : Finset I} {k m : ℕ}
  {w : X → ℝ} {Z s a c : ℝ}

def RouteSym (g : I → J → I) := ∀ i d, ∃ e, g (g i d) e = i

def visited (g : I → J → I) (i : I) : List J → Finset I
  | [] => {i}
  | d :: l => insert i (visited g (g i d) l)

def stop (g : I → J → I) (i : I) : List J → I
  | [] => i
  | d :: l => stop g (g i d) l

def Tour (g : I → J → I) (i : I) (S : Finset I) :=
  ∃ l, visited g i l = S ∧ stop g i l = i ∧ l.length + 2 = 2*S.card

theorem start (g : I → J → I) (i : I) (l : List J) : i ∈ visited g i l := by
  cases l <;> simp [visited]

theorem Tour.mem (h : Tour g i S) : i ∈ S := by
  obtain ⟨l,rfl,_⟩ := h
  exact start ..

theorem detour (hg : RouteSym g) (i : I) (l : List J) {x : I} (hx : x ∈ visited g i l)
    (d : J) : ∃ m, visited g i m = insert (g x d) (visited g i l) ∧
      stop g i m = stop g i l ∧ m.length = l.length + 2 := by
  induction l generalizing i with
  | nil =>
    simp only [visited,mem_singleton] at hx
    subst i
    obtain ⟨e,he⟩ := hg x d
    exact ⟨[d,e],by simp [visited,he],by simp [stop,he],rfl⟩
  | cons b l ih =>
    simp only [visited,mem_insert] at hx
    rcases hx with rfl|hx
    · obtain ⟨e,he⟩ := hg x d
      refine ⟨d :: e :: b :: l,?_,?_,by simp⟩
      · simp [visited,he,insert_comm]
      simp [stop,he]
    obtain ⟨m,hm,hs,hl⟩ := ih _ hx
    exact ⟨b :: m,by rw [visited,hm,visited,insert_comm],hs,by simp [hl]⟩

end XY.Square.Tracks
