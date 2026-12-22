module

public import XXZ.CloudReady

/-!
# A support and norm budget for sums of local operators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

def OnSites (s : Finset X) (A : Op X) :=
  ∀ x ∉ s, ∀ d, Commute (ladder x d) A

theorem OnSites.adj {s : Finset X} (h : OnSites s A) : OnSites s Aᴴ := by
  intro x hx d
  have he := congrArg Matrix.conjTranspose (h x hx (!d)).eq
  rw [conjTranspose_mul,conjTranspose_mul,ladder_adj,Bool.not_not] at he
  exact he.symm

inductive Pack (X : Type) [Fintype X] (n : ℕ) : ℝ → Op X → Prop where
  | atom {a : ℝ} {A : Op X} (s : Finset X) (hs : s.card ≤ n) (h : OnSites s A) (ha : ‖A‖ ≤ a) :
      Pack X n a A
  | add {a b : ℝ} {A B : Op X} (h : Pack X n a A) (g : Pack X n b B) : Pack X n (a+b) (A+B)
  | scale {a : ℝ} {A : Op X} (z : ℂ) (h : Pack X n a A) : Pack X n (‖z‖*a) (z • A)
  | bound {a b : ℝ} {A : Op X} (h : Pack X n a A) (ha : a ≤ b) : Pack X n b A

theorem Pack.le (h : Pack X n a A) : ‖A‖ ≤ a := by
  induction h with
  | atom _ _ _ ha => exact ha
  | add _ _ hh hg => exact (norm_add_le ..).trans (add_le_add hh hg)
  | scale _ _ ih => rw [norm_smul]; gcongr
  | bound _ hh ih => exact ih.trans hh

theorem Pack.nn (h : Pack X n a A) : 0 ≤ a := (norm_nonneg _).trans h.le

theorem Pack.mono (h : Pack X n a A) (hm : n ≤ m) : Pack X m a A := by
  induction h with
  | atom s hs h ha => exact .atom s (hs.trans hm) h ha
  | add _ _ hh hg => exact hh.add hg
  | scale z _ ih => exact .scale z ih
  | bound _ hh ih => exact ih.bound hh

theorem Pack.adj (h : Pack X n a A) : Pack X n a Aᴴ := by
  induction h with
  | atom s hs h ha => exact .atom s hs h.adj (adj_le ha)
  | add _ _ hh hg => rw [conjTranspose_add]; exact hh.add hg
  | scale z _ ih =>
    rw [conjTranspose_smul,← norm_star z]
    exact .scale _ ih
  | bound _ hh ih => exact ih.bound hh

theorem Pack.neg (h : Pack X n a A) : Pack X n a (-A) := by
  simpa using Pack.scale (-1:ℂ) h

theorem Pack.sub (h : Pack X n a A) (g : Pack X n b B) : Pack X n (a+b) (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Pack.zero (n : ℕ) : Pack X n 0 0 :=
  .atom ∅ (by simp) (fun _ _ _ => Commute.zero_right _) norm_zero.le

theorem Pack.sum {ι : Type} {s : Finset ι} {M : ι → Op X}
    (h : ∀ i ∈ s, Pack X n a (M i)) : Pack X n (s.card*a) (∑ i ∈ s, M i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Pack.zero (X:=X) n)
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Pack.mul_atom (h : Pack X n a A) {s : Finset X} (hs : s.card ≤ m)
    (hb : OnSites s B) (hb' : ‖B‖ ≤ b) : Pack X (n+m) (a*b) (A*B) := by
  induction h with
  | atom t ht h ha =>
    refine .atom (t ∪ s) ((card_union_le ..).trans (Nat.add_le_add ht hs)) ?_
      ((norm_mul_le ..).trans (mul_le_mul ha hb' (norm_nonneg _) ((norm_nonneg _).trans ha)))
    intro x hx d
    exact (h x (fun h => hx (mem_union_left _ h)) d).mul_right
      (hb x (fun h => hx (mem_union_right _ h)) d)
  | add _ _ hh hg => rw [add_mul,add_mul]; exact hh.add hg
  | scale _ _ ih => rw [Matrix.smul_mul,mul_assoc]; exact .scale _ ih
  | bound _ hh ih => exact ih.bound (mul_le_mul_of_nonneg_right hh ((norm_nonneg _).trans hb'))

theorem Pack.mul (h : Pack X n a A) (g : Pack X m b B) : Pack X (n+m) (a*b) (A*B) := by
  induction g with
  | atom _ hs hb hb' => exact h.mul_atom hs hb hb'
  | add _ _ hh hg => rw [mul_add,mul_add]; exact hh.add hg
  | scale _ _ ih => rw [Matrix.mul_smul,mul_left_comm]; exact .scale _ ih
  | bound _ hh ih => exact ih.bound (mul_le_mul_of_nonneg_left hh h.nn)

end XY.Square.Strand
