module

public import XXZ.DotsShapes

/-!
# Real quadratic forms on finite lists of spin tensors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

variable {α β δ : Type} {R : Type} [AddCommMonoid R]

def total (l : List α) (f : α → R) := (l.map f).sum

@[simp] theorem total_nil (f : α → R) : total [] f = 0 := rfl

@[simp] theorem total_cons (a : α) (l : List α) (f : α → R) :
    total (a::l) f = f a + total l f := rfl

@[simp] theorem total_append (l m : List α) (f : α → R) :
    total (l++m) f = total l f + total m f := by simp [total]

@[simp] theorem total_map (l : List α) (f : α → β) (g : β → R) :
    total (l.map f) g = total l (fun a => g (f a)) := by simp [total,Function.comp_def]

@[simp] theorem total_flat (l : List α) (f : α → List β) (g : β → R) :
    total (l.flatMap f) g = total l (fun a => total (f a) g) := by
  induction l <;> simp_all

theorem total_eq {l : List α} {f g : α → R} (h : ∀ a ∈ l, f a = g a) :
    total l f = total l g := congrArg List.sum (List.map_congr_left h)

theorem total_add (l : List α) (f g : α → R) :
    total l (fun a => f a + g a) = total l f + total l g := List.sum_map_add

theorem total_mul {S : Type} [Semiring S] (l : List α) (c : S) (f : α → S) :
    total l (fun a => c * f a) = c * total l f := List.sum_map_mul_left ..

theorem total_mul' {S : Type} [Semiring S] (l : List α) (c : S) (f : α → S) :
    total l (fun a => f a * c) = total l f * c := List.sum_map_mul_right ..

theorem total_comm (l : List α) (m : List β) (f : α → β → R) :
    total l (fun a => total m (f a)) = total m (fun b => total l fun a => f a b) := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [total_cons,total_add,ih]

theorem total_nonneg {l : List α} {f : α → ℝ} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ total l f :=
  List.sum_nonneg fun i hi => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi; exact h a ha

theorem all_in {F : Filter δ} {l : List α} {p : α → δ → Prop}
    (h : ∀ a ∈ l, ∀ᶠ w in F, p a w) : ∀ᶠ w in F, ∀ a ∈ l, p a w :=
  (eventually_all_finite (I := {a | a ∈ l}) l.finite_toSet).2 h

abbrev Form (α : Type) := α → α → ℝ
def bil (l m : List (α × ℤ)) (q : Form α) :=
  total l fun a => total m fun b => (a.2:ℝ) * (b.2:ℝ) * q a.1 b.1

theorem bil_add (l m : List (α × ℤ)) (q r : Form α) :
    bil l m (fun a b => q a b + r a b) = bil l m q + bil l m r := by
  simp only [bil,mul_add,total_add]

theorem bil_mul (l m : List (α × ℤ)) (c : ℝ) (q : Form α) :
    bil l m (fun a b => c * q a b) = c * bil l m q := by
  simp only [bil,← total_mul]
  exact total_eq fun a _ => total_eq fun b _ => by ring

def Accept (r : Bool) (A : Tile) := Fit A ∧ (r = true → Near A)

def PSD (r : Bool) (q : World → Form Tile) : Prop :=
  ∀ (l : List (Tile × ℤ)), (∀ a ∈ l, Accept r a.1) →
    ∀ᶠ w in large, 0 ≤ bil l l (q w)

end XY.Square.Dots
