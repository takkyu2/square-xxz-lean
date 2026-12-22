module

public import XXZ.TileSafety

/-!
# Lift connected tiles to the current bound without fixing a sector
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
  {T : Finset (Site L)} {f g : Site L} {σ : Config (Site L)}

structure Mesh (U : Point → Finset (Site L)) (V : Point → Prop) (T : Finset (Site L))
    (m : ℕ) : Prop where
  sub : ∀ i, V i → U i ⊆ T
  bond : ∀ i l, Steps V i l → ∀ f ∈ U i, ∀ g ∈ U l, Close m f g

def EndAt (U : Point → Finset (Site L)) (T : Finset (Site L)) (m : ℕ)
    (x : Point) (f : Site L) := f ∈ T ∧ ∀ g ∈ U x, Close m f g

theorem Mesh.go (hM : Mesh U V T m) (hf : EndAt U T m x f) (hg : EndAt U T m y g)
    (h : let Q := fun i => V i ∧ fine ψ δ U σ i
         Q x ∧ Q y ∧ Chain (Steps Q) j x y) :
    Via ψ δ T m (j+2) f g σ := by
  let Q := fun i => V i ∧ fine ψ δ U σ i
  obtain ⟨hx,hy,h⟩ := h
  have hh (i) (hi : Q i) : ∃ z ∈ U i, δ < Shear.rate ψ σ z false := hi.2
  choose! w hw hr using hh
  let R := fun a d => (a,d) ∈ arcs m T ∧ (a=f ∨ δ < Shear.rate ψ σ a false) ∧
    (d=g ∨ δ < Shear.rate ψ σ d false)
  have hT (i) (hi : Q i) := hM.sub i hi.1 (hw i hi)
  have hl : R f (w x) :=
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hf.1,hT _ hx⟩,hf.2 _ (hw _ hx)⟩,Or.inl rfl,Or.inr (hr _ hx)⟩
  have hu : R (w y) g :=
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hT _ hy,hg.1⟩,(hg.2 _ (hw _ hy)).symm⟩,Or.inr (hr _ hy),Or.inl rfl⟩
  have hw' : Chain R (j*1) (w x) (w y) := by
    refine h.map w ?_
    rintro a d ⟨ha,hd,he⟩
    exact .put ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hT _ ha,hT _ hd⟩,
        hM.bond a d ⟨ha.1,hd.1,he⟩ _ (hw _ ha) _ (hw _ hd)⟩,
      Or.inr (hr _ ha), Or.inr (hr _ hd)⟩ (.stop _)
  rw [Nat.mul_one] at hw'
  exact .put hl (hw'.cat (.put hu (.stop _)))

theorem Plan.unit (H : Plan ψ δ U V n b k r c) (hv : V x) :
    Sparse ψ δ (U x) :=
  ⟨H.magnet x hv,fun i hi => (H.initial x hv i hi).trans (H.total _ (Nat.zero_le _))⟩

theorem Plan.transfer (H : Plan ψ δ U V n b k r c) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hb : Wide b) (hv : Covered V (units b k) o)
    (hx : Inside (units b k) o x) (hy : Inside (units b k) o y)
    (hM : Mesh U V T m) (hf : EndAt U T m x f) (he : EndAt U T m y g)
    (hc : Control ψ a p) {w : Wave (Site L)} (hw : mass w ≤ 1) :
    let q := risk δ n b k
    let R := wireCost a δ m (walkCost b k+2)
    let B := mistakes a δ p (q+q) (Real.exp (-((8*δ)^2/24)*n)) m n (arcs m T).card
    ‖br w (SwapTail.current f g *ᵥ ψ)‖ ≤
      2*√((R+R) * (2*(ev w (gapOp t K μ h E L)).re/t)) + 2*√(B+B) := by
  have hs := (H.connect ht hk hh hg hd hb hv hx hy).mono le_rfl fun _ => hM.go hf he
  have ha := H.size x (hv _ hx)
  have hu := H.size y (hv _ hy)
  have hr := SwapTail.transfer ht hk hh hg hd hd' hc hs hf.2 he.2 (H.unit (hv _ hx))
    (H.unit (hv _ hy)) (ha.trans hu.symm) hw
  rw [ha] at hr
  exact hr

end XY.Square.Tile
