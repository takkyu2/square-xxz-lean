module

public import XXZ.MastWatch

/-!
# Moment of the event counts on any separated family
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

theorem events (M : Board L N) (hp : Sleet.Fits p M.n R)
    {v : I → p.Blocks} (hs : Dawn.Separate p v) :
    Sleet.Cost M.weight M.norm (Fintype.card I*(rate*(R:ℝ)^3))
      (fun u => ∑ i, (Sun.count p (v i) u:ℝ)) := by
  have he : ∀ i, (Set.univ : Set I).PairwiseDisjoint (fun j => Sun.window p (v j) i) :=
    Gale.watches hs (fun i => Sun.all_inside p (v i))
  have hh := Gale.random (t:=1/2) (K:=1+M.d) (δ:=M.mesh) (Z:=M.norm) M.total
    (by norm_num) (by linarith [M.scene.hd]) (Frost.dtpos M.scene.hb N)
    (Gale.join fun i => Sun.window p (v i)) (by norm_num : (0:ℝ) ≤ 1)
  have hc := sum_le_sum (s:=univ) fun i _ => watch M hp (v i)
  rw [← Finset.mul_sum,← Gale.add_intensity _ _ _ he,sum_const,card_univ,nsmul_eq_mul] at hc
  refine (hh.raise M.hz hc).le M.hw (fun u => ?_)
  rw [one_mul,Gale.add_hits u he]
  simp only [Gale.count_eq,Sun.count,le_refl]

theorem translate {i j : p.Blocks} (h : Region.Close p i j) (a : p.Blocks) :
    Region.Close p (i+a) (j+a) := by
  have hh {l : ℕ} [NeZero l] {x y : Fin l} (hx : Region.near x y) (z : Fin l) :
      Region.near (x+z) (y+z) := by
    rcases hx with hx|hx|hx
    · exact .inl (by rw [hx])
    · exact .inr (.inl (by rw [add_right_comm,hx]))
    exact .inr (.inr (by rw [add_right_comm,hx]))
  exact ⟨hh h.1 a.1,hh h.2.1 a.2.1,hh h.2.2 a.2.2⟩

end XY.Square.Mast
