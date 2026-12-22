module

public import XXZ.BandsNet

/-!
# Interleaving four prices and two six-component quadrature vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def lanes (T : Chart) : Data := fun h => T (h%4) (h/4%6) (h/24)

def foldPrice (T : Chart) := Strip.Lanes.form 480 144 (lanes T)

theorem chunks_int (s n : ℕ) (g : Data) :
    ∑ i ∈ range (s*n), g i = ∑ a ∈ range s, ∑ i ∈ range n, g (a*n+i) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

theorem fold_eq (T : Chart) :
    foldPrice T = ∑ j ∈ range 6, ∑ i ∈ range 6, ∑ k ∈ range 4,
      T k i j * 2^(480*(j*24+(i*4+k))) := by
  rw [foldPrice,Strip.Lanes.form,show 144=6*24 by decide,chunks_int]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => arg 1; rw [show 24=6*4 by decide]
  rw [chunks_int]
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
  dsimp only [lanes]
  simp only [mem_range] at hi hk
  rw [show (j*24+(i*4+k))%4=k by omega,show (j*24+(i*4+k))/4%6=i by omega,
    show (j*24+(i*4+k))/24=j by omega]

def rowPack (w n : ℕ) (X : Data) := isum n (fun i => X i * 2^(w*i))
theorem row_pack (w n : ℕ) (X : Data) : rowPack w n X = Strip.Lanes.form w n X :=
  isum_eq ..

theorem triple (D X Y : Data) :
    foldPrice (fun k i j => D k * X i * Y j) =
      rowPack 480 4 D * rowPack 1920 6 X * rowPack 11520 6 Y := by
  rw [fold_eq,row_pack,row_pack,row_pack]
  simp only [Strip.Lanes.form,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [show 480*(j*24+(i*4+k))=11520*j+(1920*i+480*k) by omega,pow_add,pow_add]
  ring

theorem fold_sum {α : Type} (s : Finset α) (T : α → Chart) :
    foldPrice (fun k i j => ∑ p ∈ s, T p k i j) = ∑ p ∈ s, foldPrice (T p) :=
  form_sum 480 144 s (fun p => lanes (T p))

theorem fold_totals (n I J : ℕ) (Z : Tokens) :
    foldPrice (totalsAt n I J Z) =
      ∑ p, rowPack 480 4 (data (Z p)) * rowPack 1920 6 (avgInt n I p.1) *
        rowPack 11520 6 (avgInt n J p.2) := by
  unfold totalsAt
  rw [fold_sum univ (fun p : Pin => fun k i j =>
    data (Z p) k * avgInt n I p.1 i * avgInt n J p.2 j)]
  exact sum_congr rfl fun p _ => triple ..

end XY.Square.Bands.Ledger
