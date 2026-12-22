module

public import XXZ.DotsStencil

/-!
# Dot products, determinant and cross-product tensor components
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

open Dye

abbrev Shape (α : Type) := ℕ × List α
abbrev Tile := Shape Cell

def push {α β : Type} (f : α → β) (A : Shape α) : Shape β := (A.1,A.2.map f)

@[simp] theorem push_id {α : Type} (A : Shape α) : push id A = A := by simp [push]

theorem push_comp {α β γ : Type} (f : α → β) (g : β → γ) (A : Shape α) :
    push g (push f A) = push (g ∘ f) A := by simp [push]

def tops : ℕ → Dye → Pattern
  | 0, z => [(false,[])]
  | 1, a => [(false,[a])]
  | 2, x => [(false,[y,z]),(true,[z,y])]
  | 2, y => [(false,[z,x]),(true,[x,z])]
  | 2, z => [(false,[x,y]),(true,[y,x])]
  | 3, z => [(false,[x,y,z]),(false,[y,z,x]),(false,[z,x,y]),
      (true,[x,z,y]),(true,[z,y,x]),(true,[y,x,z])]
  | _, _ => []

def fill : ℕ → Pattern → Pattern
  | 0, s => s
  | n+1, s => (fill n s).flatMap fun a =>
    [(a.1,a.2 ++ [x,x]),(a.1,a.2 ++ [y,y]),(a.1,a.2 ++ [z,z])]

def row (k n : ℕ) (c : Dye) : Pattern := fill ((n-k)/2) (tops k c)

def sound (k n : ℕ) : Bool :=
  [x,y,z].all fun c => cut n (c != z) (row k n c)

def Fit (A : Tile) := sound A.1 A.2.length = true ∧ A.2.Nodup

def Near (A : Tile) := ∀ x ∈ A.2, 0 ≤ x.1

def part (w : World) (A : Tile) (c : Dye) := art w A.2 (row A.1 A.2.length c)

variable {A B : Tile}

theorem Fit.cut_ok (ha : Fit A) (c) :
    cut A.2.length (c != z) (row A.1 A.2.length c) := by
  exact List.all_eq_true.mp ha.1 c (by cases c <;> simp)

theorem Fit.push_ok (ha : Fit A) (hf : Function.Injective f) : Fit (push f A) := by
  exact ⟨by simpa [push] using ha.1,ha.2.map hf⟩

theorem Lift.part_move {e : Equiv.Perm (Site w.L)} (h : Lift w f e g) (ha : Fit A) (c) :
    MovesOp e (part w A c) (factor g (c != z) • part w (push f A) c) := by
  simpa only [part,push,List.length_map] using h.art_move (ha.cut_ok c)

theorem Fit.twins (ha : Fit A) (hn : Near A) (c) :
    ∀ᶠ w in large, Twins (Mirror.line w.hl false 0) (part w A c) (part w (push wall A) c) := by
  simpa only [part,push,List.length_map] using art_twins (ha.cut_ok c) hn

theorem Fit.adj (ha : Fit A) (c) :
    ∀ᶠ w in large, (part w A c)ᴴ = ((-1:ℂ)^A.2.length) • part w A c :=
  art_adj (ha.cut_ok c) ha.2

def gram (w : World) (A B : Tile) (c) := (ev w.ψ ((part w A c)ᴴ * part w B c)).re
def full (w : World) (A B : Tile) := gram w A B x + gram w A B y + gram w A B z

theorem gram_swap (w : World) (A B : Tile) (c) : gram w A B c = gram w B A c := by
  have h := congrArg Complex.re (ev_adjoint w.ψ ((part w A c)ᴴ * part w B c))
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Complex.conj_re] at h
  exact h.symm

theorem full_swap (w : World) (A B) : full w A B = full w B A := by
  unfold full
  simp only [gram_swap w A B]

theorem Motion.full_move (h : Motion w f) (ha : Fit A) (hb : Fit B) :
    full w (push f A) (push f B) = full w A B := by
  obtain ⟨e,g,he⟩ := h.lift
  have hc (c) : gram w (push f A) (push f B) c = gram w A B c := by
    have hb' (u v) : br (move e u) (move e v) = br u v :=
      Equiv.sum_comp (actConfig e) (fun σ => conj (u σ) * v σ)
    have hd := hb' (part w A c *ᵥ w.ψ) (part w B c *ᵥ w.ψ)
    rw [← he.part_move ha c,← he.part_move hb c,he.fixed,br_mul,br_mul,
      conjTranspose_smul,Complex.star_def,factor_conj,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,factor_sq he.unit,one_smul] at hd
    exact congrArg Complex.re hd
  simp only [full,hc]

end XY.Square.Dots
