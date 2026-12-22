module

public import XXZ.QuayDown

/-!
# Transport from the clean width to any prescribed dyadic descendant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Quay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ}

def band (M : Board L N) (l : ℕ) :=
  ∀ j B : ℕ, 2^l ≤ B → j ≤ 3*l → M.B = 2^(j+1)*B →
    Kite.Scale L N M.n B M.β M.d (tol M.e j)

theorem climb (hh : High M.e M.k l) (hs : band M l) (t : Tower j p q) (eq : q = M.p)
    (hp : Sleet.Fits p M.n B) (hb : 2^l ≤ B) (hj : j ≤ 3*l) (hk : M.B = 2^j*B) :
    ∃ P, holds M p P (lower M j) ∧ Paid (p:=p) M B j P := by
  induction t generalizing B with
  | unit p =>
    subst p
    rw [pow_zero,one_mul] at hk
    subst B
    exact ⟨_,start M⟩
  | @next p q r j h t ih =>
    have hv : Sleet.Fits q M.n (2*B) := by
      refine ⟨h.t.trans ?_,h.x.trans (by rw [hp.x]),h.y.trans (by rw [hp.y])⟩
      rw [hp.time]; ring
    obtain ⟨Q,hq,he⟩ := ih eq hv (by omega) (by omega) (by rw [hk,pow_succ,mul_assoc])
    have hB : NeZero B := ⟨((show (0:ℕ) < 2^l by positivity).trans_le hb).ne'⟩
    exact ⟨_,carry h hq,down h hp (hs j B hb (by omega) hk) hh hb (by omega) hk he⟩

end XY.Square.Quay
