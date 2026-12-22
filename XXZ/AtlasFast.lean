module

public import XXZ.AtlasMotions
public import XXZ.TraceWalk

/-!
# Checking long tensor identities by sorting their reduced Pauli strings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}

def digit : Dye → ℕ
  | .x => 1
  | .y => 3
  | .z => 5

def encode : Trace → ℕ
  | [] => 0
  | a::l => Nat.shiftLeft (Nat.add (Nat.mul 6 (encode l)) (digit a.2)) a.1

theorem encode_cons (i c l) : encode ((i,c)::l) = 2^i * (6*encode l + digit c) := by
  simp [encode,Nat.shiftLeft_eq,mul_comm]

theorem digit_odd (c n) : ¬2 ∣ (6*n + digit c) := by
  cases c <;> simp only [digit] <;> omega

theorem exponent {a b i j : ℕ} (ha : ¬ 2 ∣ a) (h : 2^i * a = 2^j * b) : j ≤ i := by
  by_contra! hl
  obtain ⟨k,hk⟩ := pow_dvd_pow (2:ℕ) (show i+1 ≤ j from hl)
  rw [hk,pow_succ,mul_assoc,mul_assoc] at h
  exact ha ⟨_,(Nat.mul_right_inj (Nat.two_pow_pos _).ne').mp h⟩

theorem encode_inj : Function.Injective encode := by
  intro x y
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons a l =>
      obtain ⟨i,c⟩ := a
      rw [encode_cons,encode]
      have h : 0 < digit c := by cases c <;> decide
      exact fun he => False.elim ((show 0 < 2^i * (6*encode l + digit c) by positivity).ne' he.symm)
  | cons a l ih =>
    obtain ⟨i,c⟩ := a
    cases y with
    | nil =>
      rw [encode_cons,encode]
      have h : 0 < digit c := by cases c <;> decide
      exact fun he => False.elim ((show 0 < 2^i * (6*encode l + digit c) by positivity).ne' he)
    | cons b u =>
      obtain ⟨j,d⟩ := b
      rw [encode_cons,encode_cons]
      intro he
      have hi := Nat.le_antisymm (exponent (digit_odd d _) he.symm) (exponent (digit_odd c _) he)
      subst j
      have hu := (Nat.mul_right_inj (Nat.two_pow_pos _).ne').mp he
      cases c <;> cases d <;> simp only [digit] at hu <;> first | omega | rw [ih (show encode l = encode u by omega)]

abbrev Terms := Lin ℕ

def encoded (z : Product) (k : ℤ) : Terms :=
  let t := normal z.2
  let x := coeff (Nat.add z.1 t.1)
  bif x == 0 then [] else [(encode t.2,k*x)]

def expandAll (k : ℤ) (v : Poly) := v.flatMap (fun z => encoded z k)

def rest (l : Lin (Pairs ℕ)) := l.flatMap fun a => expandAll (-a.2) (pairsPoly a.1)

def cancel (l : Terms) :=
  ((Bands.Spins.arrange 14 l).foldr Bands.Spins.splice []).filter (fun a => a.2 != 0)

def fast (T : Template) :=
  (cancel (expandAll 1 (product T.left T.right) ++ rest T.rhs)).isEmpty

def decoded (p : ℕ → Cell) (w : World) (i : ℕ) := read p w (Function.invFun encode i)

variable {p : ℕ → Cell}

theorem clean_val (l : Terms) (f : ℕ → ℝ) : val f (cancel l) = val f l := by
  have hf (r : Terms) : val f (r.filter fun a => a.2 != 0) = val f r := by
    induction r with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a.2 = 0
      · simp only [List.filter_cons,h,bne_self_eq_false,Bool.false_eq_true,ite_false,ih]
        simp [val,h]
      · simp only [List.filter_cons,bne_iff_ne,ite_eq_left h,val,total_cons] at ih ⊢
        rw [ih]
  have hs (a : ℕ × ℤ) (r : Terms) :
      val f (Bands.Spins.splice a r) = (a.2:ℝ) * f a.1 + val f r := by
    cases r with
    | nil => rfl
    | cons b r =>
      simp only [Bands.Spins.splice,cond_eq_ite,Nat.beq_eq]
      split
      · rename_i h; simp only [val,total_cons,h,Int.cast_add,add_mul,add_assoc]
      · rfl
  have hm (r : Terms) : val f (r.foldr Bands.Spins.splice []) = val f r := by
    induction r with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons,hs,ih]; rfl
  rw [cancel,hf,hm]
  exact ((Bands.Spins.arrange_perm 14 l).map _).sum_eq

theorem one_val (hp : Function.Injective p) (z) (k : ℤ) :
    ∀ᶠ w in large, val (decoded p w) (encoded z k) =
      (k:ℝ) * (ev w.ψ (unitOp w p z)).re := by
  filter_upwards [normal_real hp z.1 z.2] with w hw
  rw [unitOp,hw]
  simp only [encoded,Nat.add_eq,cond_eq_ite,beq_iff_eq]
  split
  · rename_i h; simp [h,val]
  · simp only [val,total_cons,total_nil,add_zero,decoded,Int.cast_mul,mul_assoc,
      Function.leftInverse_invFun encode_inj _]

theorem all_val (hp : Function.Injective p) (k : ℤ) (v : Poly) :
    ∀ᶠ w in large, val (decoded p w) (expandAll k v) =
      (k:ℝ) * (ev w.ψ (evaluate w p v)).re := by
  induction v with
  | nil => simp [expandAll,evaluate,val]
  | cons z v ih =>
    filter_upwards [ih,one_val hp z k] with w hw h'
    simp only [expandAll,val,List.flatMap_cons,total_append,evaluate,total_cons,ev_add,
      Complex.add_re,mul_add] at hw h' ⊢
    rw [hw,h']

theorem rest_val (hp : Function.Injective p) (l) :
    ∀ᶠ w in large, val (decoded p w) (rest l) = -val (fun u => moment w (carry p u)) l := by
  induction l with
  | nil => simp [rest,val]
  | cons a l ih =>
    filter_upwards [ih,all_val hp (-a.2) (pairsPoly a.1)] with w hw h'
    simp only [rest,val,List.flatMap_cons,total_append,total_cons] at hw h' ⊢
    rw [hw,h',pairs_eval,Int.cast_neg,neg_mul,← neg_add]
    rfl

theorem fast_ok {T : Template} (h : fast T) (hp : Function.Injective p) :
    ∀ᶠ w in large, full w (push p T.left) (push p T.right) =
      val (fun u => moment w (carry p u)) T.rhs := by
  filter_upwards [all_val hp 1 (product T.left T.right),rest_val hp T.rhs] with w hw h'
  have he := clean_val (expandAll 1 (product T.left T.right) ++ rest T.rhs) (decoded p w)
  rw [List.isEmpty_iff.mp h] at he
  simp only [val,total_nil,total_append] at he hw h'
  rw [hw,h',product_eval,Int.cast_one,one_mul,← sub_eq_add_neg,eq_comm,sub_eq_zero] at he
  exact he

structure Proof where
  T : Template
  n : ℕ
  valid : fast T
  bound : T.sized n

abbrev Rules := ℕ → Proof

end XY.Square.Dots.Atlas
