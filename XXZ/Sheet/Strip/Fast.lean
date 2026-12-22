module

public import XXZ.Sheet.Strip.Vertical

/-!
# Unsigned accumulation with a checksum lane for bias correction

The low lane holds the sum of the left row. This allows the inner loop
to use only multiplication and addition of naturals. Only the two common
biases are removed at the end. Equality with signed accumulation is exact.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset

def sumProd (a x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y::ys => (x &&& ((1 <<< a) - 1)) * y + sumProd a (x >>> a) ys

def rowSum (a : ℕ) (x k : ℕ) : ℕ := ∑ i ∈ range k, digit a x i

def tagLane (b y : ℕ) : ℕ := 1 + (y <<< b)

def mass (a b : ℕ) (z : ℕ) : ℕ := (z &&& ((1 <<< b)-1)) * offset a

def fastRow (a c b n : ℕ) (x : ℕ) (ys : List ℕ) : ℕ :=
  let z := sumProd a x (ys.map (tagLane b))
  let top := (offset b + offset a * ys.length * offset c) * spaced b n
  top + (z >>> b) - (offset a * ys.sum + mass c b z * spaced b n)

def fast (a c b n : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.map fun x => fastRow a c b n x ys

def wide (c b n d : ℕ) (ys : List ℕ) := ys.map (enlarge c b n d)

variable {a c b n d : ℕ} {ys : List ℕ}

theorem sumProd_cons (a x y : ℕ) (ys : List ℕ) :
    sumProd a x (y :: ys) = digit a x 0 * y + sumProd a (x >>> a) ys := by
  simp [sumProd,digit,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod]

theorem rowSum_succ (a x k : ℕ) :
    rowSum a x (k+1) = digit a x 0 + rowSum a (x >>> a) k := by
  rw [rowSum, sum_range_succ', add_comm,rowSum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [digit,digit,← Nat.shiftRight_add,Nat.mul_succ,add_comm a]

theorem rowSum_bound (a x k : ℕ) : rowSum a x k ≤ k * 2^a := by
  unfold rowSum
  simpa using sum_le_sum (s := range k) fun i _ =>
    show digit a x i ≤ 2^a from (Nat.mod_lt _ (by positivity)).le

theorem sumProd_tag (a b x : ℕ) (ys : List ℕ) :
    sumProd a x (ys.map (tagLane b)) = rowSum a x ys.length + sumProd a x ys * 2^b := by
  induction ys generalizing x with
  | nil => simp [sumProd,rowSum]
  | cons y ys ih =>
    rw [List.map_cons,sumProd_cons,sumProd_cons,ih,List.length_cons,rowSum_succ,
      tagLane,Nat.shiftLeft_eq]
    ring

theorem signed_eq (a c b n x : ℕ) (ys : List ℕ) :
    accum a (offset a) x (ys.map (linear b n (offset c))) =
      (sumProd a x ys:ℤ) - (offset a:ℤ) * ys.sum -
      ((rowSum a x ys.length:ℤ) - (offset a:ℤ) * ys.length) * offset c * spaced b n := by
  induction ys generalizing x with
  | nil => simp [sumProd,accum,rowSum]
  | cons y ys ih =>
    rw [List.map_cons,accum,ih,sumProd_cons,List.length_cons,rowSum_succ,
      List.sum_cons,scalar,linear]
    push_cast
    ring

theorem fastRow_eq (hb : ys.length * 2^a < 2^b) (c n x : ℕ) :
    fastRow a c b n x ys = ((offset b:ℤ) * spaced b n +
      accum a (offset a) x (ys.map (linear b n (offset c)))).toNat := by
  have hu := (rowSum_bound a x ys.length).trans_lt hb
  rw [fastRow, signed_eq, sumProd_tag, mass, Nat.shiftLeft_eq, one_mul,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hu,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu]
  rw [← Int.toNat_sub]
  congr 1
  push_cast
  ring

theorem fast_eq (hb : ys.length * 2^a < 2^b) (c n d : ℕ) (xs : List ℕ) :
    fast a c b n xs (wide c b n d ys) = finish b n (times a xs (extend c b n d ys)) := by
  simp only [fast, finish, times, List.map_map, Function.comp_def]
  refine List.map_congr_left fun x _ => ?_
  rw [fastRow_eq (by simpa only [wide,List.length_map] using hb)]
  simp [wide,extend,Function.comp_def]

end Strip.Lanes

end SquareBand
