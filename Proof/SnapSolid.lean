import SnapAssembly
import QuantRoutes
import FlatInteger
import SolverDeformPerturb

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open ExplicitNormal EffectivePlane TriangleTree.Deform Quant Grid
open ExplicitFile ContinuousBlooming.Drawings

variable {α : Type} {k B H p : ℕ} {g : α → V} {f : α → R} {a b c d : α}
    {t u : Tagged α}

def panels (g : α → V) (B p H : ℕ) (t u : Tagged α) (a b c d : α) : List (Triangle α) :=
  let s := fixedStart g B p H a b c d
  ((routes t a b c d ++ routes u a b c d).map
    (evaluate g (stableAllowance B p H) s)).flatMap Quant.Row.faces

def capped (B p H : ℕ) := max (B+1+p) ((2^H)^32 * (amount B p H+1))

theorem snap_shell (r : Robust (k+1) B p f g) (enough : k+1 ≤ p)
    (hd : Four.distinct (a,b,c,d)) (left : Branch f H a b c d t)
    (right : Branch f H a b c d u)
    (distinct : ([a,b,c,d] ++ t.keys ++ u.keys).Nodup) :
    let h := jointPoints g B p H t u a b c d
    (∀ j ∈ panels g B p H t u a b c d, j.Valid h) ∧
    (∀ i, dist (lift (h i)) (f i) < step k) ∧ (∀ i, Bound (capped B p H) (h i)) ∧
    General (lift ∘ h) ∧ ∀ z : ℝ, 0 < z → General (fun i => z • lift (h i)) := by
  obtain ⟨_,ps,L,U,close,size,gen,scaled⟩ := two_sides r hd left right distinct
  refine ⟨?_,?_,size,gen,scaled⟩
  · intro j hj
    simp only [panels,List.map_append,List.flatMap_append,List.mem_append] at hj
    exact hj.elim (route_faces ps L j) (route_faces ps U j)
  intro i
  have bound := step_down (show k+1 ≤ stableBits B p by unfold stableBits; omega)
  exact (close i).trans_le (by simpa only [half_step] using add_le_add bound (le_refl (step (k+1))))

variable [Fintype α]

theorem solid (k H : ℕ) (h : ∀ i, ‖f i‖ ≤ 2^B) (hd : Four.distinct (a,b,c,d))
    (left : Branch f H a b c d t) (right : Branch f H a b c d u)
    (distinct : ([a,b,c,d] ++ t.keys ++ u.keys).Nodup)
    {K : Set (Set α)} {δ : ℝ} (small : step k ≤ δ / 4)
    (gap : Gap K f δ) (ball : BoundsBall (mesh K f)) :
    let p := costs (k+1) (Fintype.card α)
    ∃ (g q : α → V), (∀ j ∈ panels g B p H t u a b c d, j.Valid q) ∧
      (∀ i, dist (lift (q i)) (f i) < step k) ∧
      (∀ i, Bound (capped B p H) (q i)) ∧
      (∀ z : ℝ, 0 < z → General (fun i => z • lift (q i))) ∧
      BoundsBall (mesh K (lift ∘ q)) ∧ Gap K (lift ∘ q) (δ/2) ∧
      ∃ U, Moves K f (lift ∘ q) U := by
  obtain ⟨g,r⟩ := robust_regularize (k+1) h
  obtain ⟨pan,near,size,_,gen⟩ := snap_shell r (by unfold costs tier; omega) hd left right distinct
  let q := jointPoints g B (costs (k+1) (Fintype.card α)) H t u a b c d
  have p (i) : dist ((lift ∘ q) i) (f i) ≤ δ/4 := (near i).le.trans small
  exact ⟨g,q,pan,near,size,gen,gap.ball p ball,gap.survives p,gap.realize p⟩

#print axioms solid
end SaddleMount.TrianglePair.Approx
end
