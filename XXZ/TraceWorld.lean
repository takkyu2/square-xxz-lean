module

public import XXZ.TraceJoin

/-!
# Recovering every grand canonical ground vector from the reflection-positive representative
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum
open Ledger Factor

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {C : Chart} {v : Ledger.Note} {b : ℝ}

theorem equal_profile (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (hf : Ground t K (2*K) L φ) (a : ℝ) :
    moments hf a = moments hg a := by
  funext n z
  have he (q) : modeCost hf q z n = modeCost hg q z n := by
    rw [modeCost,modeCost,coeff,coeff,one_sided,one_sided,Poles.unique hl ht hk hg hf]
  simp only [moments,mixedCost,he]

theorem Reaches.yields (hq : Quiet C) (h : Reaches C v b) :
    Yields 1 (1/3) b (program C) (finalBill v) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hk : (0:ℝ) < 2*(1/2) := by norm_num
  conv => arg 1; rw [← show 2*(1/2:ℝ) = 1 by norm_num]
  intro ε hε
  filter_upwards [from_boxes (h ε hε)] with L hL hl ψ hg
  obtain ⟨φ,hφ,hp⟩ := Dots.choose ht hl
  let w : World := ⟨L,1/2,φ,ht,hl,2*(1/2),hk,hφ,hp⟩
  have hu := hL w rfl rfl rfl
  rw [profile_eq w rfl rfl] at hu
  have he : moments (w.at_iso rfl) (1/3) = moments hg (1/3) := equal_profile hl ht hk hg hφ _
  rw [he] at hu
  have hd : Eligible (moments hg (1/3)) :=
    fun z i j => mixed_bound hk.le (by norm_num) hg (by norm_num) z i j
  rw [even_total hq,show 1-1/3+(1/3)/(2*(1/2):ℝ) = 1 by norm_num]
  linarith only [hu,margin_le v hd C]

theorem Reaches.detect {C₀ : Chart} {r s : Ledger.Rows}
    (hb : Rays.Backs C₀ (Rays.base C₀ r s)) (hn : 0 < strength (program C₀))
    (hp : Pays Bank (program C₀) (finalBill v))
    (h : Reaches (Rays.base C₀ r s) v b) : Detected (1/2) 1 (1/3) b :=
  detection (by decide : 2 ≤ Bank) (by norm_num) (by norm_num) (by norm_num) hn hp
    (hb.yields (by norm_num) (by norm_num) (h.yields (quiet C₀ r s)))

end XY.Square.Bands.Spins
