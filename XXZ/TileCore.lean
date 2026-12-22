module

public import XXZ.TileBox

/-!
# An explicit connected core at each length scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}

def units (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => units b j * b j

def walkCost (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 4*b j*(walkCost b j+1)+walkCost b j

def Live (b : ℕ → ℕ) (P : Point → Prop) : ℕ → Point → Prop
  | 0, o => P o
  | j+1, o => ¬Scattered (b j) (fun i => ¬Live b P j (loc o (units b j) i))

def removed (b : ℕ → ℕ) (P : Point → Prop) (j : ℕ) (o i : Point) :=
  ¬Live b P j (loc o (units b j) i)

def Core (b : ℕ → ℕ) (P : Point → Prop) : ℕ → Point → Point → Prop
  | 0, o, x => P x ∧ o = x
  | j+1, o, x => ∃ i, Kept (b j) (removed b P j o) i ∧ Core b P j (loc o (units b j) i) x

def Wide (b : ℕ → ℕ) := ∀ j, 5 ≤ b j

theorem Wide.pos (hb : Wide b) (j : ℕ) : 0 < units b j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => exact Nat.mul_pos ih (by have := hb j; omega)

theorem Core.sub (h : Core b P j o x) : P x ∧ Inside (units b j) o x := by
  induction j generalizing o with
  | zero =>
    obtain ⟨hp,rfl⟩ := (show P x ∧ o = x from h)
    exact ⟨hp,by simp [units,Inside]⟩
  | succ j ih =>
    rw [Core] at h
    obtain ⟨i,hi,hx⟩ := h
    exact ⟨(ih hx).1,(ih hx).2.lift hi.1⟩

theorem link (hb : Wide b) (hu : Live b P j u) (hv : Live b P j v)
    (he : Adj (units b j) u v) : Touch (Steps P) (Core b P j u) (Core b P j v) := by
  induction j generalizing u v with
  | zero => exact ⟨u,v,⟨hu,rfl⟩,⟨hv,rfl⟩,hu,hv,he⟩
  | succ j ih =>
    change ¬Scattered (b j) (removed b P j u) at hu
    change ¬Scattered (b j) (removed b P j v) at hv
    obtain ⟨a,ha,ha₁,ha₂⟩ := common (hb j) hu hv (f:=Prod.fst) (fun _ _ h => h.1)
    obtain ⟨d,hd,hd₁,hd₂⟩ := common (hb j) hu hv (f:=Prod.snd) (fun _ _ h => h.2.2.1)
    obtain ⟨i,l,hi,hl,hi',hl',h⟩ :=
      align (n:=units b j) (m:=b j) he (by have := hb j; omega) a d ha hd
    have hiu : Kept (b j) (removed b P j u) i :=
      ⟨hi,hi'.imp (fun h => by rw [h]; exact ha₁) (fun h => by rw [h]; exact hd₁)⟩
    have hlv : Kept (b j) (removed b P j v) l :=
      ⟨hl,hl'.imp (fun h => by rw [h]; exact ha₂) (fun h => by rw [h]; exact hd₂)⟩
    obtain ⟨x,y,hx,hy,hxy⟩ := ih (not_not.mp hiu.good) (not_not.mp hlv.good) h
    exact ⟨x,y,⟨i,hiu,hx⟩,⟨l,hlv,hy⟩,hxy⟩

theorem joined (hb : Wide b) (hu : Live b P j u) :
    Diameter (Steps P) (walkCost b j) (Core b P j u) := by
  induction j generalizing u with
  | zero =>
    intro x y hx hy
    rw [Core] at hx hy
    rw [hx.2.symm,hy.2.symm]
    exact .stop _
  | succ j ih =>
    intro x y hx hy
    rw [Core] at hx hy
    obtain ⟨i,hi,hx⟩ := hx
    obtain ⟨l,hl,hy⟩ := hy
    change ¬Scattered (b j) (removed b P j u) at hu
    have hw := weave (hb j) hu i l hi hl
    refine through (U:=fun i => Core b P j (loc u (units b j) i)) hw ?_
      (ih (not_not.mp hl.good)) x y hx hy
    rintro a d ⟨ha,hd,he⟩
    exact ⟨ih (not_not.mp ha.good),link hb (not_not.mp ha.good)
      (not_not.mp hd.good) (loc_adj he u _)⟩

end XY.Square.Tile
