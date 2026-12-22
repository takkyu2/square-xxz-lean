module

public import XXZ.BandsBalance

/-!
# Restoring the deleted center with an explicit all-inclusive allowance
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def Reachable (C : Chart) := ∀ x y k, screen (program C) x y k ≤ 10

def Bank := (2:ℕ)^24

theorem start_account {C : Chart} (hv : Reachable C) :
    Account (program C) Bank 2 (39/2000000) (0,0) :=
  Account.begin (by decide) (by decide) hv (by norm_num [Bank])

def finalBill (v : Note) : Bill :=
  fun M r => value (unroll v.1) v.2 M r / (Bank:ℝ)^2 + 1/50000

theorem retrieve_odd {T : Chart} {z : ℤ} (ht : Size T (2^471)) (he : z = foldPrice T)
    (hk : k < 4) (hn : n ≤ 5) (M : Moments) :
    oddRow M n (whole (mirror (unroll z) k)) = oddRow M n (whole (mirror T k)) := by
  change (∑ p ∈ disc n, whole _ p * M n p) = ∑ p ∈ disc n, whole _ p * M n p
  refine sum_congr rfl fun p hp => ?_
  have hs := mem_disc.mp hp
  unfold SwapTail.count at hs
  have hi : p.1.natAbs < 6 := by omega
  have hj : p.2.natAbs < 6 := by omega
  rw [whole,mirror,recover ht he hk hi hj,recover ht he hk hj hi]
  rfl

set_option exponentiation.threshold 512 in
theorem close_account {P : Program} {v : Note}
    (h : Account P Bank Bank (39/2000000) v) : Pays Bank P (finalBill v) := by
  obtain ⟨T,ht,he,hb⟩ := h
  have hu := ht.relax (by decide : (Bank:ℤ)^2*2^417 ≤ 2^471)
  refine (hb.weaken (A':=finalBill v) ?_).endgame
  intro M r _ _
  rw [measure,finalBill,value,value,oddTerms,oddTerms,
    retrieve_odd hu he (by decide : 1 < 4) (by decide : 1 ≤ 5),
    retrieve_odd hu he (by decide : 2 < 4) (by decide : 3 ≤ 5),
    retrieve_odd hu he (by decide : 3 < 4) (by decide : 5 ≤ 5)]
  norm_num [Bank,rounding]
  linarith

end XY.Square.Bands.Ledger
