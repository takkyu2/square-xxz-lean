module

public import XXZ.DotsBilinear

/-!
# Parity decomposition and positivity for the reflected data blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

variable {A B : Tile}

def odd (A : Tile) : Bool := A.2.length % 2 == 1
def code (A B : Tile) : ℤ := if odd A then (if odd B then -1 else 0) else
  (if odd B then 0 else 1)

def reversePart (w : World) (A : Tile) (c) (b : Bool) :=
  if odd A = b then part w A c else 0

def half (w : World) (A B : Tile) (c) (b) :=
  (ev w.ψ (reversePart w A c b * reversePart w (push wall B) c b)).re

theorem psd_half (c b) : PSD true (fun w A B => half w A B c b) := by
  intro l hl
  have he : ∀ᶠ w in large, ∀ a ∈ l, Twins (Mirror.line w.hl false 0)
      (reversePart w a.1 c b) (reversePart w (push wall a.1) c b) := by
    apply all_in
    intro a ha
    obtain ⟨hf,hn⟩ := hl a ha
    filter_upwards [hf.twins (hn rfl) c] with w hw
    rw [reversePart,reversePart,show odd (push wall a.1) = odd a.1 by simp [odd,push]]
    split
    · exact hw
    · exact Twins.zero _
  filter_upwards [he] with w hw
  have hh := (lin_twins (d:=Mirror.line w.hl false 0) l (fun a => reversePart w a c b)
    (fun a => reversePart w (push wall a) c b) hw).pos w.pos
  rw [expand] at hh
  exact hh

theorem part_adjoint (ha : Fit A) (c) :
    ∀ᶠ w in large, (part w A c)ᴴ = if odd A then -part w A c else part w A c := by
  filter_upwards [ha.adj c] with w hw
  rcases Nat.even_or_odd A.2.length with h|h
  · simp only [hw,h.neg_one_pow,one_smul,odd,Nat.even_iff.mp h]; rfl
  · simp only [hw,h.neg_one_pow,neg_one_smul,odd,Nat.odd_iff.mp h]; rfl

theorem join_half (ha : Fit A) (B : Tile) (c) :
    ∀ᶠ w in large, (code A B:ℝ) * gram w A (push wall B) c =
      half w A B c false + half w A B c true := by
  filter_upwards [part_adjoint ha c] with w hw
  have hh : odd (push wall B) = odd B := by simp [odd,push]
  cases h : odd A <;> cases k : odd B <;>
    simp [code,gram,hw,half,reversePart,hh,h,k,ev_neg]

theorem psd_reverse (c) :
    PSD true (fun w A B => (code A B:ℝ) * gram w A (push wall B) c) := by
  intro l hl
  have hj : ∀ᶠ w in large, ∀ a ∈ l, ∀ b ∈ l,
      (code a.1 b.1:ℝ) * gram w a.1 (push wall b.1) c =
        half w a.1 b.1 c false + half w a.1 b.1 c true :=
    all_in fun a ha => all_in fun b _ => join_half (hl a ha).1 b.1 c
  filter_upwards [hj,psd_sum (psd_half c false) (psd_half c true) l hl] with w hw h'
  refine h'.trans_eq ?_
  exact total_eq fun a ha => total_eq fun b hb => congrArg _ (hw a ha b hb).symm

def base (r : Bool) (w : World) (A B : Tile) :=
  if r then (code A B:ℝ) * full w A (push wall B) else full w A B

theorem psd_base (r) : PSD r (base r) := by
  cases r
  · exact psd_full
  · change PSD true (fun w A B => (code A B:ℝ) * full w A (push wall B))
    simp only [full,mul_add]
    exact psd_sum (psd_sum (psd_reverse _) (psd_reverse _)) (psd_reverse _)

theorem wall_twice (u : Tile) : push wall (push wall u) = u := by
  rw [push_comp,show wall ∘ wall = id by funext x; simp [wall],push_id]

theorem inj_wall : Function.Injective wall := by
  apply Function.Involutive.injective
  intro x
  simp [wall]

theorem base_sym (r) (w) (ha : Fit A) (hb : Fit B) : base r w A B = base r w B A := by
  have he : code A B = code B A := by
    unfold code
    cases odd A <;> cases odd B <;> rfl
  cases r
  · exact full_swap w A B
  simp only [base,ite_true,he]
  rw [← (wall_move w).full_move ha (hb.push_ok inj_wall),wall_twice,full_swap]

end XY.Square.Dots
