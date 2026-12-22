module

public import XXZ.TraceFire

/-!
# Compression and propagation of the three exact vector expansions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

abbrev Terms := Lin ℕ

def splice (a : ℕ × ℤ) : Terms → Terms
  | [] => [a]
  | b::l => bif Nat.beq a.1 b.1 then (b.1,a.2+b.2)::l else a::b::l


def blend : ℕ → Terms → Terms → Terms
  | 0, u, v => u ++ v
  | _+1, [], v => v
  | _+1, u, [] => u
  | n+1, a::u, b::v =>
    bif Nat.ble a.1 b.1 then a::blend n u (b::v) else b::blend n (a::u) v

theorem blend_perm (n) (u v) : (blend n u v).Perm (u++v) := by
  induction n generalizing u v with
  | zero => exact .refl _
  | succ n ih =>
    cases u with
    | nil => simp [blend]
    | cons a u =>
      cases v with
      | nil => simp [blend]
      | cons b v =>
        simp only [blend,cond_eq_ite]
        split
        · exact (ih u _).cons _
        · exact ((ih (a::u) v).cons _).trans List.perm_middle.symm

def arrange : ℕ → Terms → Terms
  | 0, u => u
  | n+1, u =>
    bif Nat.ble u.length 1 then u else
      let k := u.length/2
      blend u.length (arrange n (u.take k)) (arrange n (u.drop k))

theorem arrange_perm (n) (u) : (arrange n u).Perm u := by
  induction n generalizing u with
  | zero => exact .refl _
  | succ n ih =>
    simp only [arrange,cond_eq_ite]
    split
    · exact .refl _
    · exact (blend_perm _ _ _).trans (by
        apply ((ih _).append (ih _)).trans
        rw [List.take_append_drop])

def clean (l : Terms) :=
  ((arrange 11 l).foldr splice []).filter (fun a => a.2 != 0)

theorem clean_eq (l : Terms) (f : ℕ → Op (Site w.L)) : lin (clean l) f = lin l f := by
  have hf (r : Terms) : lin (r.filter fun a => a.2 != 0) f = lin r f := by
    induction r with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a.2 = 0
      · simp only [List.filter_cons,h,bne_self_eq_false,Bool.false_eq_true,ite_false,ih]
        simp [lin,h]
      · simp only [List.filter_cons,bne_iff_ne,ite_eq_left h,lin,total_cons] at ih ⊢
        rw [ih]
  have hs (a : ℕ × ℤ) (r : Terms) :
      lin (splice a r) f = (a.2:ℂ) • f a.1 + lin r f := by
    cases r with
    | nil => rfl
    | cons b r =>
      simp only [splice,cond_eq_ite,Nat.beq_eq]
      split
      · rename_i h; simp only [lin,total_cons,h,Int.cast_add,add_smul,add_assoc]
      · rfl
  have hm (r : Terms) : lin (r.foldr splice []) f = lin r f := by
    induction r with
    | nil => rfl
    | cons a r ih => rw [List.foldr_cons,hs,ih]; rfl
  rw [clean,hf,hm]
  exact ((arrange_perm 11 l).map _).sum_eq

def walkOK : Terms → List (List Hit) → Bool
  | [], [] => true
  | a::l, u::v => planned a.1 u && walkOK l v
  | _, _ => false

def work : Terms → List (List Hit) → Terms
  | a::l, u::v =>
    ((u.flatMap Hit.action).map fun b => (b.1,a.2*b.2)) ++ work l v
  | _, _ => []

theorem scaled_lin (x : ℤ) (l : Terms) (f : ℕ → Op (Site w.L)) :
    lin (l.map fun b => (b.1,x*b.2)) f = (x:ℂ) • lin l f := by
  induction l with
  | nil => simp [lin]
  | cons a l ih =>
    simp only [lin,total_cons,List.map_cons,Int.cast_mul,smul_add,smul_smul] at ih ⊢
    rw [ih]

theorem propagation {l : Terms} {v : List (List Hit)} (h : walkOK l v) (p : Cell) (c : Dye) :
    ∀ᶠ w in large, deriv w (lin l (tensor w p c)) = lin (work l v) (tensor w p c) := by
  induction l generalizing v with
  | nil =>
    cases v
    · simp [work,lin,deriv,adOp]
    contradiction
  | cons a l ih =>
    cases v with
    | nil => contradiction
    | cons u v =>
      rw [walkOK,Bool.and_eq_true] at h
      filter_upwards [ih h.2,hits h.1 p c] with w hw h'
      have hd (A B : Op (Site w.L)) :
          deriv w ((a.2:ℂ) • A + B) = (a.2:ℂ) • deriv w A + deriv w B := by
        rw [deriv,deriv,deriv,ad_linear,ad_smul,smul_add,smul_comm (a.2:ℂ)]
      have app (x y : Terms) : lin (x++y) (tensor w p c) =
          lin x (tensor w p c) + lin y (tensor w p c) := total_append ..
      rw [work,app,scaled_lin (w:=w)]
      change deriv _ ((a.2:ℂ) • tensor w p c a.1 + lin l _) = _
      rw [hd,hw,h']

end XY.Square.Bands.Spins
