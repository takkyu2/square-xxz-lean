module

public import XXZ.WeldLoss

/-!
# Removing arbitrary lengths outside an off-diagonal observation window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

structure Frame (p : RailSystem α I) (n N l : ℕ) where
  Ext : Type
  finite : Fintype Ext
  cut : (Ext × Rail α n) ≃ Rail α N
  fits : l+n ≤ N
  read : ∀ x s (i : Fin (n+1)) (j : Fin (N+1)), j.val = l+i.val → cut (x,s) j = s i
  fixed : ∀ x s t (j : Fin (N+1)), (j.val < l ∨ l+n < j.val) → cut (x,s) j = cut (x,t) j
  mass : ∀ s t : Rail α n, s 0 = t 0 → s (Fin.last n) = t (Fin.last n) →
    ∑ x, p.mix N (cut (x,s)) (cut (x,t)) = p.mix n s t

namespace Frame

open RailSystem
attribute [instance] finite

variable {p : RailSystem α I} {N l : ℕ} (F : Frame p n N l)

def empty (p : RailSystem α I) (n) : Frame p n n 0 where
  Ext := Unit
  finite := inferInstance
  cut := Equiv.punitProd _
  fits := by simp
  read := by
    intro x s i j h
    have : j = i := Fin.ext (by omega)
    subst j; rfl
  fixed := by intro x s t j h; omega
  mass := by
    intro s t _ _
    rw [Fintype.sum_unique]
    rfl

theorem first_eq (x) {s t : Rail α n} (he : s 0 = t 0) :
    F.cut (x,s) 0 = F.cut (x,t) 0 := by
  by_cases e : l = 0
  · rw [F.read x s 0 0 (by simp [e]),F.read x t 0 0 (by simp [e]),he]
  exact F.fixed x s t 0 (by simp; omega)

theorem last_eq (x) {s t : Rail α n} (he : s (Fin.last n) = t (Fin.last n)) :
    F.cut (x,s) (Fin.last N) = F.cut (x,t) (Fin.last N) := by
  have := F.fits
  by_cases e : l+n = N
  · rw [F.read x s (Fin.last n) _ (by simp [e]),F.read x t (Fin.last n) _ (by simp [e]),he]
  exact F.fixed x s t _ (by simp; omega)

theorem push_mass (s t : Rail α n) (h₁ : s 0 = t 0) (h₂ : s (Fin.last n) = t (Fin.last n)) :
    (∑ z : α × F.Ext, p.mix (N+1) (front z.1 (F.cut (z.2,s))) (front z.1 (F.cut (z.2,t)))) = p.mix n s t := by
  rw [Fintype.sum_prod_type,sum_comm]
  refine Eq.trans ?_ (F.mass s t h₁ h₂)
  refine sum_congr rfl fun x _ => ?_
  exact p.erase_front (n := N) (s := F.cut (x,s)) (t := F.cut (x,t))
    (F.first_eq x (s := s) (t := t) h₁) (F.last_eq x (s := s) (t := t) h₂)

def push : Frame p n (N+1) (l+1) where
  Ext := α × F.Ext
  finite := inferInstance
  cut := (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl α) F.cut).trans
      (Fin.consEquiv (fun _ : Fin ((N+1)+1) => α)))
  fits := by have := F.fits; omega
  read := by
    rintro ⟨a,x⟩ s i j h
    change front a (F.cut (x,s)) j = _
    induction j using Fin.cases with
    | zero => simp at h; omega
    | succ j =>
      rw [front_succ]
      exact F.read x s i j (by simp at h; omega)
  fixed := by
    rintro ⟨a,x⟩ s t j h
    change front a (F.cut (x,s)) j = front a (F.cut (x,t)) j
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [front_succ,front_succ]
      exact F.fixed x s t j (by simp at h; omega)
  mass := F.push_mass

theorem extend_mass (s t : Rail α n) (h₁ : s 0 = t 0) (h₂ : s (Fin.last n) = t (Fin.last n)) :
    (∑ z : α × F.Ext, p.mix (N+1) (back (F.cut (z.2,s)) z.1) (back (F.cut (z.2,t)) z.1)) = p.mix n s t := by
  rw [Fintype.sum_prod_type,sum_comm]
  refine Eq.trans ?_ (F.mass s t h₁ h₂)
  refine sum_congr rfl fun x _ => ?_
  exact p.erase_back (n := N) (s := F.cut (x,s)) (t := F.cut (x,t))
    (F.first_eq x (s := s) (t := t) h₁) (F.last_eq x (s := s) (t := t) h₂)

def extend : Frame p n (N+1) l where
  Ext := α × F.Ext
  finite := inferInstance
  cut := (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl α) F.cut).trans
      (Fin.snocEquiv (fun _ : Fin ((N+1)+1) => α)))
  fits := by have := F.fits; omega
  read := by
    rintro ⟨a,x⟩ s i j h
    change back (F.cut (x,s)) a j = _
    induction j using Fin.lastCases with
    | last => have := F.fits; simp at h; omega
    | cast j =>
      rw [back_cast]
      exact F.read x s i j (by simp at h; omega)
  fixed := by
    rintro ⟨a,x⟩ s t j h
    change back (F.cut (x,s)) a j = back (F.cut (x,t)) a j
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      rw [back_cast,back_cast]
      exact F.fixed x s t j (by simp at h; omega)
  mass := F.extend_mass

theorem exists_frame (p : RailSystem α I) {n N l} (h : l+n ≤ N) :
    Nonempty (Frame p n N l) := by
  have he (r) : Nonempty (Frame p n (n+r) 0) := by
    induction r with
    | zero => exact ⟨empty p n⟩
    | succ r ih => exact ⟨ih.some.extend⟩
  have hl (k r) : Nonempty (Frame p n (n+r+k) k) := by
    induction k with
    | zero => exact he r
    | succ k ih => exact ⟨ih.some.push⟩
  simpa only [show n+(N-(l+n))+l = N by omega] using hl l (N-(l+n))

end Frame

end XY.Square.Weld
