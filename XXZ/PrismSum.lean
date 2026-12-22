module

public import XXZ.PrismTicket

/-!
# Combining coefficients of equal powers and colours
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

open Spins

def idx (k i : ℕ) := Nat.add i (Nat.shiftLeft k 20)
def exponent (x : ℕ) := Nat.shiftRight x 20

def mon (D : Index) (w : World) (d : ℝ) (x : ℕ) :=
  d^exponent x * face D w (idOf x)

theorem id_lt (x : ℕ) : idOf x < 2^20 :=
  Nat.and_le_right.trans_lt (by decide)

theorem at_idx (D w d k i) :
    mon D w d (idx k (idOf i)) = d^k * face D w (idOf i) := by
  have pair (a : ℕ) (h : a < 2^20) :
      exponent (idx k a) = k ∧ idOf (idx k a) = a := by
    change ((a + (k <<< 20)) >>> 20) = k ∧ ((a + (k <<< 20)) &&& (2^20-1)) = a
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h,
      Nat.add_mul_div_right _ _ (show 0 < (2:ℕ)^20 by decide),Nat.div_eq_of_lt h,zero_add]
    exact ⟨rfl,rfl⟩
  have h := pair _ (id_lt i)
  rw [mon,h.1,h.2]

def suma (l : Terms) (f : ℕ → ℝ) := Dots.total l fun a => (a.2:ℝ)*f a.1

theorem clean_sum (l : Terms) (f : ℕ → ℝ) : suma (Spins.clean l) f = suma l f := by
  have hf (r : Terms) : suma (r.filter fun a => a.2 != 0) f = suma r f := by
    induction r with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a.2 = 0
      · simp only [List.filter_cons,h,bne_self_eq_false,Bool.false_eq_true,ite_false,ih]
        simp [suma,h]
      · simp only [List.filter_cons,bne_iff_ne,ite_eq_left h,suma,total_cons] at ih ⊢
        rw [ih]
  have hs (a : ℕ × ℤ) (r : Terms) :
      suma (splice a r) f = (a.2:ℝ) * f a.1 + suma r f := by
    cases r with
    | nil => rfl
    | cons b r =>
      simp only [splice,cond_eq_ite,Nat.beq_eq]
      split
      · rename_i h; simp only [suma,total_cons,h,Int.cast_add,add_mul,add_assoc]
      · rfl
  have hm (r : Terms) : suma (r.foldr splice []) f = suma r f := by
    induction r with
    | nil => rfl
    | cons a r ih => rw [List.foldr_cons,hs,ih]; rfl
  rw [Spins.clean,hf,hm]
  exact ((arrange_perm 11 l).map _).sum_eq


structure Page where
  ok : Bool
  items : Terms

def none : Page := ⟨true,[]⟩
def join (u v : Page) : Page := ⟨u.ok && v.ok,u.items++v.items⟩

def Valid (D : Index) (a : Page) (f : World → ℝ → ℝ) :=
  a.ok = true → ∀ᶠ w in large, ∀ d, suma a.items (mon D w d) = f w d

theorem Valid.join {D : Index} {a b : Page} {f g}
    (h : Valid D a f) (k : Valid D b g) :
    Valid D (join a b) (fun w d => f w d + g w d) := by
  intro he
  have hh := (Bool.and_eq_true _ _ |>.mp he)
  filter_upwards [h hh.1,k hh.2] with w hf hg d
  simp only [Prism.join,suma,total_append] at *
  rw [hf,hg]

theorem Valid.none (D) : Valid D none (fun _ _ => 0) :=
  fun _ => Eventually.of_forall fun _ _ => rfl

end XY.Square.Dots.Prism
