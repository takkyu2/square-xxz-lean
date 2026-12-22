module

public import XXZ.AtlasGram

/-!
# Combining reflection and square symmetry channels before contraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}

structure Node where
  site : ℕ
  images : List ℕ
  row : Index

structure Channel where
  mode : Mode
  format : Format
  depth : ℕ
  slot : ℕ
  signs : List ℤ
  copies : ℕ

def Node.part (a : Node) (c : Channel) : Item :=
  ⟨a.site, a.images.zip c.signs, a.row c.slot⟩

def Channel.allowed (c : Channel) (a : Node) := (a.part c).audit c.mode

def Channel.entry (c : Channel) (w : World) (a b : Node) :=
  (c.copies:ℝ) * weighted c.format c.depth c.mode w (a.part c) (b.part c)

abbrev Family := List Channel
abbrev Region := List Node

variable {F : Family} {p q : Region}

def Good (F : Family) (p : Region) :=
  ∀ c ∈ F, ∀ a ∈ p, Valid c.mode (a.part c)

def Certified (F : Family) :=
  ∀ c ∈ F, c.format.ready c.depth = true

def audit (F : Family) (p : Region) :=
  F.all (fun c => p.all (c.allowed))

theorem good (h : audit F p) : Good F p := by
  simp only [audit,List.all_eq_true] at h
  exact fun c hc a ha => checked (h c hc a ha)

theorem certified (h : F.all fun c => c.format.ready c.depth) : Certified F :=
  List.all_eq_true.mp h

def bond (F : Family) (w : World) (a b : Node) := total F fun c => c.entry w a b

def blockForm (F : Family) (w : World) (p q : Region) :=
  total p fun a => total q fun b => bond F w a b

theorem bond_symm (hf : Certified F) (ha : Good F p) (hb : Good F q)
    {a b} (h₁ : a ∈ p) (h₂ : b ∈ q) (w) : bond F w a b = bond F w b a := by
  apply total_eq
  intro c hc
  rw [Channel.entry,Channel.entry,swap (hf c hc) (ha c hc a h₁) (hb c hc b h₂)]

theorem blocks_pos (hf : Certified F) (hp : Good F p) :
    ∀ᶠ w in large, 0 ≤ blockForm F w p p := by
  induction F with
  | nil => exact Eventually.of_forall fun w => by simp [blockForm,bond,total]
  | cons c f ih =>
    have hv : Legal c.mode (p.map (fun a => a.part c)) := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      exact hp _ List.mem_cons_self _ hu
    have ht := ih (fun d hd => hf d (List.mem_cons_of_mem _ hd))
      (fun d hd => hp d (List.mem_cons_of_mem _ hd))
    filter_upwards [gram_positive (hf c List.mem_cons_self) hv,ht] with w ha hb
    have h := add_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c.copies) ha) hb
    simpa only [blockForm,bond,rect,total_map,total_cons,Channel.entry,total_add,total_mul] using h

def adjust (x : ℤ) : List ℤ → List ℤ → List ℤ
  | [], u => u
  | i::l, [] => Int.mul x i :: adjust x l []
  | i::l, j::u => Int.add (Int.mul x i) j :: adjust x l u

def onImages (f : ℕ → ℝ) (l : List ℕ) (z : List ℤ) := val f (l.zip z)

theorem adjust_ok (x : ℤ) (l u : List ℤ) (v : List ℕ) (f) :
    onImages f v (adjust x l u) = (x:ℝ) * onImages f v l + onImages f v u := by
  induction l generalizing u v with
  | nil => simp [adjust,onImages,val]
  | cons i l ih =>
    cases v with
    | nil => simp [onImages,val]
    | cons j v =>
      specialize ih (u.tail) v
      cases u <;> simp only [onImages,val,adjust,List.tail_nil,List.tail_cons,List.zip_cons_cons,
        List.zip_nil_right,total_cons,total_nil,Int.cast_mul,Int.cast_add,
        show ∀ x y : ℤ, Int.mul x y = x*y from fun _ _ => rfl,
        show ∀ x y : ℤ, Int.add x y = x+y from fun _ _ => rfl] at ih ⊢ <;>
        rw [ih] <;> ring

def Channel.weight (c : Channel) (a b : Node) :=
  Int.mul (c.copies:ℤ)
    (Int.mul (scalar c.format c.depth (a.part c) (b.part c))
      (parity c.mode.rp (odd (tile a.site)) (odd (tile b.site))))

def coefficients (a b : Node) : Family → List ℤ
  | [] => []
  | c::F => adjust (c.weight a b) c.signs (coefficients a b F)

theorem coefficients_ok (a b : Node) (hb : ∀ c ∈ F, Valid c.mode (b.part c)) (w) :
    onImages (fun i => full w (tile a.site) (tile i)) b.images (coefficients a b F) =
      bond F w a b := by
  induction F with
  | nil => simp [onImages,val,coefficients,bond]
  | cons c f ih =>
    rw [coefficients,adjust_ok,ih (fun d hd => hb d (List.mem_cons_of_mem c hd))]
    rw [bond,bond,total_cons,Channel.entry,weighted,orbit_form,← (hb c List.mem_cons_self).2]
    simp only [Channel.weight,show ∀ x y : ℤ, Int.mul x y = x*y from fun _ _ => rfl,
      Node.part,Item.info,onImages,val,total_map,Int.cast_mul,Int.cast_natCast]
    ring

end XY.Square.Dots.Atlas
