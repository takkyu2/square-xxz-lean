module

public import XXZ.DecayLong

/-!
# A uniform power law for the equal-time perpendicular spin
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


theorem signed_row (x : Cell) (N : ℕ) (hx : 2*(N:ℝ)+1 ≤ ‖x‖) :
    ∃ (b : Bool) (m n : ℕ) (y : ℤ), N ≤ m ∧ N ≤ n ∧
      (x = row b (-(m+n+1:ℤ)) y ∨ -x = row b (-(m+n+1:ℤ)) y) := by
  have he (r : ℤ) (h : 2*(N:ℝ)+1 ≤ ‖r‖) :
      ∃ n : ℕ, N ≤ n ∧ (r = -(N+n+1:ℤ) ∨ -r = -(N+n+1:ℤ)) := by
    rw [Int.norm_eq_abs] at h
    have hd : 2*(N:ℤ)+1 ≤ |r| := by exact_mod_cast h
    rw [le_abs] at hd
    exact ⟨r.natAbs - N - 1, by omega, by omega⟩
  rw [Prod.norm_def,le_max_iff] at hx
  rcases hx with ha|ha
  · obtain ⟨n,hn,hs|hs⟩ := he x.1 ha
    · exact ⟨false,N,n,x.2,le_rfl,hn,Or.inl (Prod.ext hs rfl)⟩
    · exact ⟨false,N,n,-x.2,le_rfl,hn,Or.inr (Prod.ext hs rfl)⟩
  · obtain ⟨n,hn,hs|hs⟩ := he x.2 ha
    · exact ⟨true,N,n,x.1,le_rfl,hn,Or.inl (Prod.ext rfl hs)⟩
    · exact ⟨true,N,n,-x.1,le_rfl,hn,Or.inr (Prod.ext rfl hs)⟩

theorem spatial (hr : Zone t K) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (hm : transverse ω = M t K (2*K)) (L : ℕ) (x : Cell)
    (hx : 2*(L+3:ℝ)^3+1 ≤ ‖x‖) : Real.sqrt (L+3:ℝ) * ‖spatialW ω x‖ ≤ 16 := by
  obtain ⟨a,ha,he⟩ := even_series hr.pos hr.bound hw hm
  obtain ⟨b,m,n,y,h₁,h₂,hxy⟩ := signed_row x ((L+3)^3) (by push_cast; exact hx)
  have ht := odd_decreasing ha hr hk he hw hm b
  have hc := midpoint ha hr hk he b m n y
  have hv : k ω x = k ω (row b (-(m+n+1:ℤ)) y) := by
    rcases hxy with h|h
    · rw [← h]
    rw [← h,flip hw.1]
  rw [← hv] at hc
  rw [k_norm ha hr]
  linarith only [mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg (L+3:ℝ)),
    axial hr hk hw hm b ht L h₁,axial hr hk hw hm b ht L h₂]

end XY.Square.Decay
