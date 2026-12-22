module

public import XXZ.SparFamily

/-!
# A simultaneous supply of insertion opportunities
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spar

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Tide Sail Keel Walls Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {H : ℕ} {M : Board L N}

theorem rare (hp : Sleet.Fits p M.n B) (ht : p.t.width=2*H)
    (hf : Fine (1/2) (1+M.d) M.mesh L) (hm : M.mesh*M.n=1)
    (ha : 0 ≤ a) (he : 4*(a+Real.log 2)+Real.log ((B:ℝ)^2) ≤ B/16) :
    Rare M.weight M.norm a (fun j u => ¬found p H j u) := by
  have h₁ : (H:ℝ)*M.mesh/8 = B/16 := by
    have hh : (M.n:ℝ)*B = 2*H := by exact_mod_cast hp.time.symm.trans ht
    linarith only [congrArg (· * M.mesh) hh,congrArg (· * (B:ℝ)) hm]
  have h₂ : (Fintype.card (Gale.Plot p):ℝ) = B^2 := by simp [Gale.Plot,hp.x,hp.y,pow_two]
  have hr := Ice.cover M.hw M.hz
    (show 0 ≤ 4*(a+Real.log 2) by positivity)
    (fun d => tested ht d hf (by rw [h₁,h₂];exact he))
    (H:=fun j u => ¬found p H j u)
  refine (hr ?_).restrict M.hw M.hz (by rw [Fintype.card_fin];push_cast;linarith) (fun _ _ => id)
  intro j u h
  unfold found at h
  push Not at h
  obtain ⟨d,x,hx,hh⟩ := h
  obtain ⟨q,_,rfl⟩ := mem_image.mp hx
  refine ⟨d,q,?_⟩
  intro i hi
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  exact hh b

end XY.Square.Spar
