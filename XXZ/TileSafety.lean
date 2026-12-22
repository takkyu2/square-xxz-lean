module

public import XXZ.TileSparse

/-!
# Probability of access to the shared component in the full ground law
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}
  {t K μ h E δ a p q s : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ} {A B S : Leaves}

def fine (ψ : Wave (Site L)) (δ : ℝ) (U : Point → Finset (Site L)) (σ : Config (Site L))
    (x : Point) := Has ψ δ (U x) false σ

def loss (δ : ℝ) (n : ℕ) (b : ℕ → ℕ) (j : ℕ) :=
  (countRec b j : ℝ) * Real.exp (-((8*δ)^2/24)*↑(n*2^j : ℕ))

def risk (δ : ℝ) (n : ℕ) (b : ℕ → ℕ) : ℕ → ℝ
  | 0 => loss δ n b 0
  | j+1 => risk δ n b j + ↑(b j*b j : ℕ)*loss δ n b j

def Covered (V : Point → Prop) (m : ℕ) (u : Point) := ∀ i, Inside m u i → V i

theorem Covered.part (h : Covered V (n*m) u) (hi : Grid m i) : Covered V n (loc u n i) :=
  fun _ hx => h _ (hx.lift hi)

theorem Plan.live (H : Plan ψ δ U V n b k r c) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ)
    (hj : j ≤ k) (hv : Covered V (units b j) o) :
    Sure ψ (loss δ n b j) (fun σ => Live b (fine ψ δ U σ) j o) := by
  have hs (S : Leaves) (hs : S ∈ records b j o) :=
    (H.sparse hj hs (fun x hx => hv _ (enclosed hs x hx))).sure ht hk hh hg hd false
  have hu := Sure.bunch (records b j o) (fun S => Has ψ δ (samples U S) false)
    (a:=Real.exp (-((8*δ)^2/24)*↑(n*2^j : ℕ))) (fun S hS => by
      have he := hs S hS
      rw [(H.control hj hS (fun x hx => hv _ (enclosed hS x hx))).1] at he
      exact he)
  apply hu.mono
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (record_count b j o)) (Real.exp_pos _).le
  intro σ hσ
  by_contra hf
  obtain ⟨S,hS,h⟩ := failed hf
  obtain ⟨i,hi,hr⟩ := hσ S hS
  obtain ⟨x,hx,hi⟩ := samples_iff.mp hi
  exact h _ hx ⟨i,hi,hr⟩

def Access (b : ℕ → ℕ) (P : Point → Prop) (j : ℕ) (o x : Point) :=
  Live b P j o ∧ Core b P j o x

theorem lift_access (hi : Grid (b j) i)
    (h : Access b P j (loc o (units b j) i) x)
    (hu : ∀ v ∈ grid (b j), Live b P j (loc o (units b j) v)) :
    Access b P (j+1) o x := by
  refine ⟨?_,?_⟩
  · rw [Live]
    rintro ⟨u,_,h₁,_,hf,_⟩
    exact hf (hu u (mem_grid.mpr h₁))
  rw [Core]
  exact ⟨i,⟨hi,Or.inl (fun y hy _ hn => hn (hu y (mem_grid.mpr hy)))⟩,h.2⟩

theorem Plan.access (H : Plan ψ δ U V n b k r c) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ)
    (hb : Wide b) (hj : j ≤ k) (hv : Covered V (units b j) o)
    (hx : Inside (units b j) o x) :
    Sure ψ (risk δ n b j) (fun σ => Access b (fine ψ δ U σ) j o x) := by
  induction j generalizing o with
  | zero =>
    have he : x = o := by
      rw [units] at hx
      unfold Inside at hx
      exact Prod.ext (by omega) (by omega)
    subst x
    exact (H.live ht hk hh hg hd hj hv).mono le_rfl (fun _ h => ⟨h,h,rfl⟩)
  | succ j ih =>
    obtain ⟨i,hi,hx⟩ := Inside.sub (n:=units b j) (m:=b j) hx (hb.pos j)
    have hu := Sure.bunch (grid (b j))
      (fun v σ => Live b (fine ψ δ U σ) j (loc o (units b j) v))
      (fun v hv' => H.live ht hk hh hg hd (by omega : j ≤ k) (hv.part (mem_grid.mp hv')))
    rw [grid_card] at hu
    exact ((ih (by omega) (hv.part hi) hx).mix hu).mono le_rfl fun _ h =>
      lift_access hi h.1 h.2

theorem restrict_live (h : Covered V (units b j) o) :
    Live b (fun i => V i ∧ P i) j o ↔ Live b P j o := by
  induction j generalizing o with
  | zero => exact and_iff_right (h o (by simp [units,Inside]))
  | succ j ih =>
    rw [Live,Live]
    exact not_congr <| by
      constructor <;> rintro ⟨u,v,hu,hv,hu',hv',hn⟩
      · exact ⟨u,v,hu,hv,mt (ih (h.part hu)).mpr hu',mt (ih (h.part hv)).mpr hv',hn⟩
      exact ⟨u,v,hu,hv,mt (ih (h.part hu)).mp hu',mt (ih (h.part hv)).mp hv',hn⟩

theorem restrict_core (h : Covered V (units b j) o) :
    Core b P j o x → Core b (fun i => V i ∧ P i) j o x := by
  intro hx
  induction j generalizing o with
  | zero => exact ⟨⟨h x hx.sub.2,hx.sub.1⟩,(show P x ∧ o = x from hx).2⟩
  | succ j ih =>
    rw [Core] at hx ⊢
    obtain ⟨i,hi,hi'⟩ := hx
    refine ⟨i,⟨hi.1,?_⟩,ih (h.part hi.1) hi'⟩
    have hc {f : Point → ℕ} {a : ℕ} (hh : Clean (b j) (removed b P j o) f a) :
        Clean (b j) (removed b (fun i => V i ∧ P i) j o) f a :=
      fun z hz h₁ hh' => hh z hz h₁ (mt (restrict_live (h.part hz)).mpr hh')
    exact hi.2.imp hc hc

theorem Plan.connect (H : Plan ψ δ U V n b k r c) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ)
    (hb : Wide b) (hv : Covered V (units b k) o)
    (hx : Inside (units b k) o x) (hy : Inside (units b k) o y) :
    Sure ψ (risk δ n b k + risk δ n b k) (fun σ =>
      let Q := fun i => V i ∧ fine ψ δ U σ i
      Q x ∧ Q y ∧ Chain (Steps Q) (walkCost b k) x y) := by
  have h₁ := H.access ht hk hh hg hd hb le_rfl hv hx
  have h₂ := H.access ht hk hh hg hd hb le_rfl hv hy
  apply (h₁.mix h₂).mono le_rfl
  rintro σ ⟨⟨hu,h₁⟩,_,h₂⟩
  refine ⟨⟨hv _ hx,h₁.sub.1⟩,⟨hv _ hy,h₂.sub.1⟩,?_⟩
  have hp : Live b (fun i => V i ∧ fine ψ δ U σ i) k o := by
    exact (restrict_live hv).mpr hu
  exact joined hb hp x y (restrict_core hv h₁) (restrict_core hv h₂)

end XY.Square.Tile
