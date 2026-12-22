module

public import XXZ.PoleFull

/-!
# Commuting a left observable with a reflected Hamiltonian within its support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder
open Dots Instrument

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B H : Op X}
  {L : ℕ} {t K u : ℝ} {ψ : Wave (Site L)}

def Alone (d : Cut X I) (A : Op X) : Prop := ∃ S, d.Acting A S 1

theorem Alone.zero (d : Cut X I) : Alone d 0 := by
  obtain ⟨S,h,_⟩ := Twins.zero d
  exact ⟨S,h⟩

theorem alone_of_pair (h : Twins d A B) : Alone d A := by
  obtain ⟨S,h,_⟩ := h
  exact ⟨S,h⟩

theorem Alone.mul (ha : Alone d A) (hb : Alone d B) : Alone d (A*B) := by
  obtain ⟨S,hs⟩ := ha
  obtain ⟨T,ht⟩ := hb
  exact ⟨S*T,by simpa only [mul_one] using hs.mul ht⟩

theorem Alone.sub (ha : Alone d A) (hb : Alone d B) : Alone d (A-B) := by
  obtain ⟨S,hs⟩ := ha
  obtain ⟨T,ht⟩ := hb
  have he (v w) : d.pack (v-w) = d.pack v - d.pack w := rfl
  exact ⟨S-T,fun v => by rw [sub_mulVec,he,hs,ht,Matrix.sub_mul,Matrix.sub_mul]⟩

theorem Alone.sum {κ : Type} [Fintype κ] (F : κ → Op X) (hf : ∀ k, Alone d (F k)) :
    Alone d (∑ k, F k) := by
  choose S hs using hf
  refine ⟨∑ k, S k,fun v => ?_⟩
  rw [sum_mulVec,show d.pack _ = _ from map_sum (packMap d) _ _]
  simp only [sum_mul]
  exact sum_congr rfl fun k _ => hs k v

omit [Fintype I] in
theorem carry_mul (d : Cut X I) (A B : Op X) (Y) :
    carry d (A*B) Y = carry d A (carry d B Y) := by
  rw [carry_apply,carry_apply,carry_apply,restore,mulVec_mulVec]

omit [Fintype I] in
theorem carry_ad (d : Cut X I) (H A : Op X) (Y) :
    carry d (adOp H A) Y = carry d H (carry d A Y) - carry d A (carry d H Y) := by
  rw [← carry_mul,← carry_mul,adOp,carry_apply,sub_mulVec]
  rfl

theorem mirror_pair (h : Twins d A B) (Y) : carry d B Y = (carry d A Yᴴ)ᴴ := by
  obtain ⟨S,ha,hb⟩ := h
  rw [carry_act ha,carry_act hb,conjTranspose_one,mul_one,one_mul,conjTranspose_mul,
    conjTranspose_conjTranspose]

theorem bridge (h : Twins d A B) (hg : Good d H) (hl : Alone d (adOp H A)) :
    Twins d (adOp H A) (adOp H B) := by
  obtain ⟨S,hs⟩ := hl
  refine ⟨S,hs,fun v => ?_⟩
  have he : carry d (adOp H B) (d.pack v) = (carry d (adOp H A) (d.pack v)ᴴ)ᴴ := by
    rw [carry_ad,carry_ad,mirror_pair h,CutForm.reflect hg,mirror_pair h,← CutForm.reflect hg (d.pack v),
      conjTranspose_sub]
  rw [carry_act hs,conjTranspose_one,mul_one,conjTranspose_mul,conjTranspose_conjTranspose,
    carry_apply,restore] at he
  rwa [one_mul]

end XY.Square.Poles
