module

public import XXZ.FacetCoin

/-!
# Flipping one component sign and the exact variance of a local magnetization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y]
variable {a m ε : ℝ}

def toggle (i : D) : Equiv.Perm (D → Bool) where
  toFun f d := if d = i then !(f d) else f d
  invFun f d := if d = i then !(f d) else f d
  left_inv f := by ext d; by_cases h : d = i <;> simp [h]
  right_inv f := by ext d; by_cases h : d = i <;> simp [h]

def val (b : Bool) : ℝ := if b then 1 else -1

def magnet (v : X → Bool) := uniform (fun x => val (v x))

def fraction (q : X → D) (i : D) := share (fun x => q x = i)

omit [Fintype D] in
theorem toggle_val (i : D) (f : D → Bool) (d : D) :
    val (toggle i f d) = if d = i then -val (f i) else val (f d) := by
  by_cases h : d = i
  · subst d; cases he : f i <;> simp [val,toggle,he]
  simp [toggle,h]

omit [Fintype D] in
theorem magnet_toggle (i : D) (q : X → D) (f : D → Bool) :
    magnet (f ∘ q) - magnet (toggle i f ∘ q) = (2 * val (f i)) * fraction q i := by
  rw [magnet,magnet,← uniform_sub,fraction,share_eq,← uniform_scale]
  congr 1
  funext x
  simp only [Function.comp_apply,toggle_val]
  split
  · rename_i h
    rw [h]
    ring
  ring

theorem orthogonal (i j : D) :
    uniform (fun f : D → Bool => val (f i)*val (f j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have he (b : Bool) : val b * val b = 1 := by cases b <;> simp [val]
    simp only [he,uniform_const,ite_true]
  let g (f : D → Bool) := val (f i)*val (f j)
  have he : g ∘ toggle i = fun f => -1*g f := by
    ext f
    simp [g,toggle_val,Ne.symm h]
  have hh := uniform_comp g (toggle i)
  rw [he,uniform_scale] at hh
  rw [ite_eq_right h]
  change uniform g = 0
  linarith

theorem biased (q : X → D) (i : D) :
    uniform (fun f : D → Bool => val (f i) * magnet (f ∘ q)) = fraction q i := by
  simp only [magnet,Function.comp_apply,← uniform_scale]
  rw [uniform_outer]
  simp only [orthogonal,fraction,share_eq,eq_comm]

theorem variance (q : X → D) :
    uniform (fun f : D → Bool => (magnet (f ∘ q))^2) = uniform (fun x => fraction q (q x)) := by
  have he (f : D → Bool) : magnet (f ∘ q)^2 =
      uniform (fun x => val (f (q x)) * magnet (f ∘ q)) := by
    simp_rw [mul_comm _ (magnet _),uniform_scale]
    exact sq _
  simp_rw [he]
  rw [uniform_outer]
  simp only [biased]

end XY.Square.Facet
