module

public import XXZ.PrismTidy
public import XXZ.PrismPrice

/-!
# Integer functionals of the symmetry-reduced moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Ledger Bands.Spins

variable {D : Index} {C T : Chart} {M : Moments} {a b : ℝ} {r s : ℤ} {v : Cell}

def symmetric (M : Moments) := ∀ n p, M n (rep p) = M n p

theorem sym (w d a) : symmetric (channel w d a) := by
  intro n p
  have he : rep (rep p) = rep p := by
    simp only [rep,Prod.mk.injEq]
    have h1 : (0:ℤ) ≤ min |p.1| |p.2| := le_min (abs_nonneg _) (abs_nonneg _)
    have h2 : (0:ℤ) ≤ max |p.1| |p.2| := h1.trans min_le_max
    rw [abs_of_nonneg h1,abs_of_nonneg h2,max_eq_left min_le_max,min_eq_right min_le_max]
    exact ⟨rfl,rfl⟩
  rw [channel,he]; rfl

def major (z : Cell) := max z.1.natAbs z.2.natAbs
def minor (z : Cell) := min z.1.natAbs z.2.natAbs

def key (n i j : ℕ) := n*1024+i*32+j
def placeKey (n : ℕ) (z : Cell) := key n (major z) (minor z)
def slotVal (M : Moments) (k : ℕ) := M (k/1024) (k%1024/32,k%32)

theorem key_val (M : Moments) (n : ℕ) {i j : ℕ} (hi : i < 32) (hj : j < 32) :
    slotVal M (key n i j) = M n (i,j) := by
  simp only [key,slotVal]
  congr 1 <;> first | omega | exact Prod.ext (by simp;omega) (by simp;omega)

def cash (n : ℕ) (z : Cell) (s : ℤ) :=
  bif s == 0 then blank else testR (Nat.blt (major z) 32) (monomial (placeKey n z) s)

theorem cash_value (h : symmetric M) (n z s) :
    Means (slotVal M) (cash n z s) ((s:ℝ)*M n z) := by
  simp only [cash,cond_eq_ite,beq_iff_eq]
  split
  · rename_i he
    rw [he,Int.cast_zero,zero_mul]
    exact means_blank
  apply Means.test
  intro hv
  have hi := Nat.blt_eq.mp hv
  have hj : minor z < 32 := min_le_max.trans_lt hi
  have he := means_mono (q:=slotVal M) (placeKey n z) s
  rw [placeKey,key_val _ _ hi hj] at he
  rw [← h n z]
  simpa only [placeKey,major,minor,Nat.cast_max,Nat.cast_min,Int.natCast_natAbs,rep] using he

theorem sum_ok {α : Type} {q : ℕ → ℝ} (l : List α) (f : α → Report) (g : α → ℝ)
    (h : ∀ x ∈ l, Means q (f x) (g x)) :
    Means q (Spins.collect f l) (Dots.total l g) := by
  induction l with
  | nil => exact means_blank
  | cons a l ih =>
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end XY.Square.Dots.Prism
