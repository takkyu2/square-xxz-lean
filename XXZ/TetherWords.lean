module

public import XXZ.TetherChain
public import XXZ.PinBox
public import XXZ.NearReach

/-!
# Real occupation matrices for the full Fock space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}
variable {i j v w : Site L} {σ τ : Config (Site L)} {z : Parameters}

abbrev Rop (L : ℕ) := Matrix (Config (Site L)) (Config (Site L)) ℝ

def atom (i : Site L) (b : Bool) : Rop L := (ladder i b).map Complex.re

def word (d : Word (Site L)) : Rop L := (d.map fun a => atom a.1 a.2).prod

def pair (i j : Site L) := atom i true * atom j false

theorem atom_nn (i : Site L) (b : Bool) : NN (atom i b) := by
  intro σ τ
  simp only [atom,map_apply,ladder,Matrix.of_apply]
  split <;> simp

theorem embed_atom (i : Site L) (b : Bool) : embed (atom i b) = ladder i b := by
  ext σ τ
  simp only [embed_apply,atom,map_apply,ladder,Matrix.of_apply]
  split <;> simp

theorem embed_pair (i j : Site L) : embed (pair i j) = hop i j := by
  rw [pair,map_mul,embed_atom,embed_atom,hop]

theorem embed_word (d : Word (Site L)) : embed (word d) = wordOp d := by
  induction d with
  | nil => simp [word,wordOp]
  | cons a d ih =>
    change embed (atom a.1 a.2 * word d) = ladder a.1 a.2 * wordOp d
    rw [map_mul,embed_atom,ih]

theorem word_cat (d f : Word (Site L)) : word (d++f) = word d * word f := by
  simp [word]

theorem word_nn (d : Word (Site L)) : NN (word d) := by
  induction d with
  | nil => simpa [word] using (eye (I:=Config (Site L)))
  | cons a d ih =>
    have hh := times_nn (atom_nn a.1 a.2) ih
    simpa [word] using hh

theorem embed_adj (A : Rop L) : embed Aᵀ = (embed A)ᴴ := by
  ext σ τ
  simp [embed_apply]

theorem atom_transpose (i : Site L) (b : Bool) : (atom i b)ᵀ = atom i (!b) := by
  apply embed_inj
  rw [embed_adj,embed_atom,ladder_adj,embed_atom]

theorem pair_nn (i j : Site L) : NN (pair i j) := times_nn (atom_nn _ _) (atom_nn _ _)

theorem pair_col (h : i ≠ j) (r : SwapTail.Test (Site L)) (σ : Config (Site L)) :
    (pair i j *ᵥ r) σ = if σ i = true ∧ σ j = false then r (SwapTail.turn i j σ) else 0 := by
  have he := hop_action h (Perron.lift r) σ
  rw [← embed_pair,lift_col,← SwapTail.turn_apply] at he
  apply Complex.ofReal_injective
  rw [apply_ite ((↑) : ℝ → ℂ),Complex.ofReal_zero]
  exact he

theorem num_col (i : Site L) (r : SwapTail.Test (Site L)) (σ : Config (Site L)) :
    (pair i i *ᵥ r) σ = if σ i then r σ else 0 := by
  have he := number_action i (Perron.lift r) σ
  rw [← embed_pair,lift_col] at he
  apply Complex.ofReal_injective
  rw [apply_ite ((↑) : ℝ → ℂ),Complex.ofReal_zero]
  exact he

end XY.Square.Tether
