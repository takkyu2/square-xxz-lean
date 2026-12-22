module

public import XXZ.HullTime

/-!
# Cofinal refinement at a fixed side and inverse temperature
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Hull

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail Mast
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {m e x y : ℝ} {g T : ℕ}

theorem bound (h : Constants m e a x y c C d k) (hd : 2*(2^k)^4 ∣ L+3)
    (hw : 4*(2^k)^4 ≤ L+3) (hβ : 0 < T) (hT : 2*(2^k)^4 ∣ T)
    (ht : 4*(2^k)^4 ≤ T) (hv : (volume L+1)*(((2^k)^4:ℕ):ℝ) ≤ (T:ℝ))
    (hg : 0 < g)
    (hp : ∀ᶠ N : ℕ in atTop, localTest m e a x y C d k L T g N)
    (hb : ∀ᶠ N : ℕ in atTop, Hull.sample m e c d T L (2^k) N)
    (hr : ∀ᶠ N : ℕ in atTop, Hull.sample m e c d T L ((2^k)^4) N) :
    Bound (1/2) (1+d) T (slope a x y c C*d) L ((2^k)^4) := by
  have hh := h.band
  have he : 2 ∣ L+3 := dvd_trans (dvd_mul_right ..) hd
  have hf := Pier.sound he (a:=1/((2^k:ℕ):ℝ)) (β:=T) (t:=1/2) (K:=1+d)
    (by norm_num) (by linarith [hh.1]) (by linarith [hh.1]) (by linarith [hh.2.1])
    (by positivity) (by
      rw [← mul_div_assoc,mul_one]
      exact div_le_one_of_le₀ (sizes h.big).2.1 (by positivity)) (by positivity)
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (((hp.and hb).and hr).and hf)
  apply frequently_atTop.mpr
  intro n'
  let n := g*(n₀+n'+1)
  have hn' : 0 < n := by unfold n; positivity
  have h1 : NeZero n := ⟨by unfold n; positivity⟩
  have h2 : NeZero (T*n) := ⟨by positivity⟩
  have h3 : n₀+n'+1 ≤ T*n := (Nat.le_mul_of_pos_left _ hg).trans (Nat.le_mul_of_pos_left _ hβ)
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hn (T*n) (by omega)
  obtain ⟨hm,hq⟩ := Region.fine_time hT hd le_rfl (by linarith) n
  obtain ⟨r,hr⟩ := hm.layout
  obtain ⟨hw',hl,hv',hδ⟩ := timing rfl hr hw ht hv
  exact ⟨T*n,by omega,h2,n,h1,hq,r,hr,at_grid h hr (by positivity) hq hw' hl hv'
    (dvd_mul_right _ _) hδ h₄ h₂ h₃ h₁⟩

end XY.Square.Hull
