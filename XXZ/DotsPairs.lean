module

public import XXZ.DotsExpand

/-!
# Pauli expansion of an ordered matching and its absolute moment bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

abbrev Pairs (α : Type) := List (α × α)
abbrev Match := Pairs Cell

def flat {α : Type} (U : Pairs α) : List α := U.flatMap fun a => [a.1,a.2]
def carry {α β : Type} (p : α → β) (U : Pairs α) : Pairs β := U.map (Prod.map p p)

theorem flat_length {α : Type} (u : Pairs α) : (flat u).length = u.length * 2 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [flat,List.flatMap_cons,List.cons_append,List.nil_append,
      List.length_cons] at ih ⊢; omega

theorem flat_map {α β : Type} (p : α → β) (u : Pairs α) :
    flat (carry p u) = (flat u).map p := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [flat,carry] at ih ⊢; exact ih

theorem flat_add {α : Type} (u v : Pairs α) : flat (u++v) = flat u ++ flat v :=
  List.flatMap_append

def chain (w : World) (U : Match) :=
  (U.map fun a => link w a.1 a.2).prod

def moment (w : World) (U : Match) := (ev w.ψ (chain w U)).re

theorem chain_append (w : World) (U V : Match) :
    chain w (U++V) = chain w U * chain w V := by simp [chain]

theorem fill_len (n : ℕ) (a : Bool × Tint) (h : a ∈ fill n (tops 0 .z)) :
    a.2.length = n*2 := by
  induction n generalizing a with
  | zero => simp [fill,tops] at h; subst a; rfl
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [ih _ hb,Nat.succ_mul]

theorem fill_card (n : ℕ) : (fill n (tops 0 .z)).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he (u : Pattern) : (u.flatMap fun a => [(a.1,a.2 ++ [Dye.x,.x]),
        (a.1,a.2 ++ [.y,.y]),(a.1,a.2 ++ [.z,.z])]).length = u.length * 3 := by
      induction u <;> simp_all; omega
    rw [fill,he,ih,pow_succ]

theorem draw_pair (w : World) (u : List Cell) (x y : Cell) (s : Pattern)
    (h : ∀ a ∈ s, a.2.length = u.length) :
    draw w (u++[x,y]) (s.flatMap fun a => [(a.1,a.2 ++ [.x,.x]),(a.1,a.2 ++ [.y,.y]),
      (a.1,a.2 ++ [.z,.z])]) = draw w u s * link w x y := by
  induction s with
  | nil => simp [draw]
  | cons a s ih =>
    have hl := (h a List.mem_cons_self).symm
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,draw,
      List.zip_append hl,run_append,ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    simp only [List.zip_cons_cons,List.zip_nil_left,run,mul_one,link,pair,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,ink]
    abel

theorem draw_matching (w : World) (u : Match) :
    draw w (flat u) (fill u.length (tops 0 .z)) = chain w u := by
  induction u using List.reverseRecOn with
  | nil => simp [flat,chain,fill,tops,draw,sgn,run]
  | append_singleton u a ih =>
    rw [flat_add,List.length_append,List.length_singleton,fill,chain_append]
    change draw w (flat u ++ [a.1,a.2]) _ = _
    rw [draw_pair _ _ _ _ _ (fun b hb => (fill_len _ _ hb).trans (flat_length _).symm),ih]
    simp [chain]

def pairsPoly (u : Pairs ℕ) := lines (0,flat u) .z

theorem pairs_eval (w p u) :
    evaluate w p (pairsPoly u) = chain w (carry p u) := by
  rw [pairsPoly,lines,line_art,art,← flat_map,← draw_matching]
  simp only [row,flat_length,carry,List.length_map,Nat.sub_zero,twist,
    Nat.mul_div_cancel _ (show 0 < 2 by decide),Nat.mul_mod_left,ite_true,one_smul]

theorem moment_bound (w : World) (u : Match) : |moment w u| ≤ 3^u.length := by
  have he (s : Pattern) : ‖ev w.ψ (draw w (flat u) s)‖ ≤ s.length := by
    induction s with
    | nil => simp [draw]
    | cons a l ih =>
      rw [draw,ev_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      refine (norm_add_le _ _).trans ?_
      rw [ev_smul,norm_mul,show ‖sgn a.1‖ = 1 by cases a.1 <;> simp [sgn],one_mul]
      rw [add_comm (l.length:ℝ)]
      exact add_le_add (run_norm _ _) ih
  rw [moment,← draw_matching]
  exact (Complex.abs_re_le_norm _).trans ((he _).trans (by rw [fill_card]; norm_cast))

end XY.Square.Dots
