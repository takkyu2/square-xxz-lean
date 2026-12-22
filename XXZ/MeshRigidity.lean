module

public import XXZ.MeshChoose
public import XXZ.MeshMetric
public import XXZ.MeshTransport

/-!
# Planar rigidity of locally controlled bounded-energy potentials
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset Sources Network

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}
variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p : Parameters} {d : Sources.Regime U p} {J : Sources.Marks d κ} {V W : κ → ℝ}
variable {F G : Network.Point d → ℝ} {q : ι → ℕ}
variable {s a₀ : ι → ℕ} {A B D : ℕ}

theorem Local.rigid (hl : Local d s) (hd : Prepared d) (hm : 0 < magnetization p)
    (hs : Tendsto s U atTop) (ha : ∀ᶠ i in (U : Filter ι), a₀ i ≤ s i)
    (hf : Potential d F 2) (hc : 0 < c) (hc' : c ≤ 1)
    (hg : c/2 ≤ F (location d (fun i => a₀ i) 0) - F 0) : False := by
  obtain ⟨A,hA,h₁⟩ := hl.scale (show 0 < c/12 by positivity)
  let k := 2*A
  have hk : 0 < k := by unfold k; positivity
  let b := c/(8*k)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨B,hB,h₂⟩ := hl.scale hb
  let D := 2*B
  have hD : 0 < D := by unfold D; positivity
  let C := 8*((k*D:ℕ):ℝ)/c
  obtain ⟨n,hn⟩ := exists_nat_gt (24*(3*(2+1))*(4*C^2))
  have hn' : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt (by positivity) hn)
  let N := 2*2^n+1
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨q,hq,hq',hr⟩ := stride_exists hs ha hA hB hN (le_refl D) (le_refl k)
  have hC : Control d (grid d q N) 1 := h₁.control hq hd hm (by nlinarith) (by omega)
  have hv := samples_energy hf hd hm q (show 0 < k*D*N by positivity)
    (show 0 < D*N by positivity) N
  have hh : Slope (k*D*N) N c (field (k*D*N) (D*N) (read q F)) := by
    apply slope_of (b:=b) (by positivity) (by positivity)
    · unfold b
      push_cast
      apply le_of_eq
      field_simp
    · intro x y hx hy
      rw [show c/4 = 3*(c/12) by ring]
      exact h₁.endpoints hq (by positivity) hf hr (by linarith only [hg]) x y hx hy
    exact h₂.across hq' hb.le hf
  exact hn.not_ge (hC.bound hd hm zero_le_one hv (swap_energy hv hd hm)
    (hh.metric hc) hn' (le_refl N))

theorem Local.pair (hl : Local d s) (hd : Prepared d) (hm : 0 < magnetization p)
    (hs : Tendsto s U atTop) (ha : ∀ᶠ i in (U : Filter ι), a₀ i ≤ s i)
    {t : ℝ} (ht : Network.Test p t c) :
    Network.signal d (Network.pair (location d (fun i => a₀ i) 0) 0) t 1 < c*t^2 := by
  by_contra! he
  obtain ⟨F,hf,hg⟩ := ht.witness hd hm he
  exact hl.rigid hd hm hs ha hf ht.gap (by linarith [ht.upper]) hg

end XY.Square.Mesh
