module

public import XXZ.TileChain

/-!
# Crossings using three separated rows or columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ}
  {o u v x y i : Point} {B C A : Point → Prop} {b : ℕ → ℕ}

def Scattered (n : ℕ) (B : Point → Prop) :=
  ∃ i j, Grid n i ∧ Grid n j ∧ B i ∧ B j ∧ ¬Near i j

def Clean (n : ℕ) (B : Point → Prop) (f : Point → ℕ) (k : ℕ) :=
  ∀ i, Grid n i → f i = k → ¬B i

def Kept (n : ℕ) (B : Point → Prop) (i : Point) :=
  Grid n i ∧ (Clean n B Prod.fst i.1 ∨ Clean n B Prod.snd i.2)

theorem Kept.good (h : Kept n B i) : ¬B i := h.2.elim
  (fun a => a i h.1 rfl) (fun a => a i h.1 rfl)

theorem two_lines {f : Point → ℕ} (hf : ∀ x y, Near x y → f x ≤ f y+1)
    (hB : ¬Scattered n B) (hkm : k+1 < m) :
    Clean n B f k ∨ Clean n B f m := by
  by_contra! h
  unfold Clean at h
  push Not at h
  obtain ⟨⟨i,hi,hk,bi⟩,j,hj,hm,bj⟩ := h
  exact hB ⟨j,i,hj,hi,bj,bi,fun hn => hkm.not_ge (by rw [← hk,← hm]; exact hf _ _ hn)⟩

theorem common (hn : 5 ≤ n) (hB : ¬Scattered n B) (hC : ¬Scattered n C)
    {f : Point → ℕ} (hf : ∀ x y, Near x y → f x ≤ f y+1) :
    ∃ l < n, Clean n B f l ∧ Clean n C f l := by
  have hp (D : Point → Prop) (h : ¬Scattered n D) :
      (Clean n D f 0 ∨ Clean n D f 2) ∧ (Clean n D f 0 ∨ Clean n D f 4) ∧
      (Clean n D f 2 ∨ Clean n D f 4) :=
    ⟨two_lines hf h (by decide),two_lines hf h (by decide),two_lines hf h (by decide)⟩
  by_contra! h
  have a := hp B hB
  have b := hp C hC
  have h₀ := h 0 (by omega)
  have h₂ := h 2 (by omega)
  have h₄ := h 4 (by omega)
  tauto

theorem across (h : Clean n B Prod.snd k) (hk : k < n) {a d : ℕ} (ha : a < n) (hd : d < n) :
    Chain (Steps (Kept n B)) n (a,k) (d,k) :=
  line (fun x => (x,k)) (fun _ hi => ⟨⟨hi,hk⟩,Or.inr h⟩)
    (fun i j hi hj => by simp [Adj]; omega) ha hd

theorem along (h : Clean n B Prod.fst k) (hk : k < n) {a d : ℕ} (ha : a < n) (hd : d < n) :
    Chain (Steps (Kept n B)) n (k,a) (k,d) :=
  line (fun y => (k,y)) (fun _ hi => ⟨⟨hk,hi⟩,Or.inl h⟩)
    (fun i j hi hj => by simp [Adj]; omega) ha hd

theorem weave (hn : 5 ≤ n) (hB : ¬Scattered n B) :
    Diameter (Steps (Kept n B)) (4*n) (Kept n B) := by
  obtain ⟨a,ha,hu,_⟩ := common hn hB hB (f:=Prod.fst) (fun _ _ h => h.1)
  obtain ⟨d,hd,hv,_⟩ := common hn hB hB (f:=Prod.snd) (fun _ _ h => h.2.2.1)
  intro i j hi hj
  have hi' : Chain (Steps (Kept n B)) (n+n) i (a,d) := by
    rcases hi.2 with h|h
    · exact (along h hi.1.1 hi.1.2 hd).cat (across hv hd hi.1.1 ha)
    exact (across h hi.1.2 hi.1.1 ha).cat (along hu ha hi.1.2 hd)
  have hj' : Chain (Steps (Kept n B)) (n+n) (a,d) j := by
    rcases hj.2 with h|h
    · exact (across hv hd ha hj.1.1).cat (along h hj.1.1 hd hj.1.2)
    exact (along hu ha hd hj.1.2).cat (across h hj.1.2 ha hj.1.1)
  exact (hi'.cat hj').increase (by omega)

end XY.Square.Tile
