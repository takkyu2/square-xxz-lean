module

public import XXZ.KeelCount

/-!
# Building the intermediate stock from local tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Keel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}
def Rebate (M : Board L N) (F : Test L N) (y : ℝ) :=
  ∀ (E : Story L N → Prop) (I : Finset M.p.Blocks)
    (T : ∀ u : Story L N, Finset (Brook.Loop u))
    (Y : ∀ v : Story L N, Finset (Finset (Brook.Loop v))),
    (∀ u, E u → Sail.Room M u (T u) I) →
    (∀ u, E u → ∀ v T', Possible M u (T u) v T' → T' ∈ Y v) →
    event (fun u => M.weight u * Real.exp (y*M.d*(∑ z, F u (pool M u (T u) I) z))) E ≤
      ∑ v, M.weight v * (Y v).card

theorem stock (hC : 27 ≤ C) (hp : Sleet.Fits p M.n (2^l)) (t : Tower j p M.p)
    (hr : M.R = M.B^4) (hw : Wide L N M.n M.R) (he : 0 < M.e) (hu : M.e ≤ 1)
    (hk : M.k = j+l) (h₁ : 2*l ≤ M.k) (h₂ : M.k ≤ 4*l)
    (hh : High M.e M.k l) (hs : Quay.band M l)
    (hf : ∀ u P z, 0 ≤ F u P z) (hy : Rebate M F y)
    (hb : Rare M.weight M.norm (scaleRate M.k) (missed M p (2^l) a F)) :
    ∃ D : Stock M, D.Passage a ∧ D.Frequent (effort M.e) C ∧ D.Recovery y := by
  obtain ⟨P,hg,hP⟩ := Quay.finish hh hs t hp he.le (by omega) hk
  let w := Shore.join t (Shore.join M.s M.a)
  obtain ⟨hw',hl⟩ := length w hp hr
  have ha : 2^l ≤ M.B := by rw [M.scene.size];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd : M.B ≤ M.R := by rw [hr];exact le_self_pow₀ M.scene.pos (by decide)
  let D : Stock M := ⟨p,2^l,ha,by positivity,hw,hd,hp,by rw [hw']; exact dvd_mul_left ..,w.up,w.at_mark,
    fun u => univ.filter (fun i => bad M p P (2^l) a F i u),F,hf⟩
  refine ⟨D,?_,rates hC hl (effort M.e) w (cost h₁ he hu hP hb),hy⟩
  intro u H hu z hn
  exact supply hp hg u H hu z (fun hh => hn (mem_filter.mpr ⟨mem_univ _,hh⟩))

end XY.Square.Keel
