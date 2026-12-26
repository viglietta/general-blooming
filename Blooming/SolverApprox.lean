import SolverMesh

namespace FiniteDrawing.FiniteZero
open Set
open scoped unitInterval

variable {X : Type} [MetricSpace X] {S C : Set X} {δ : ℝ} {x y : X}

inductive Approx (S : Set X) (δ : ℝ) : {a b : X} → Path a b → Prop
  | leaf {a b} {p : Path a b} {U : Set X} (sub : U ⊆ S) (conn : IsPreconnected U)
      (small : ∀ v ∈ U, ∀ w ∈ U, Dist.dist v w ≤ δ) (ha : a ∈ U) (hb : b ∈ U)
      (near : ∀ t, Dist.dist (p t) a ≤ δ) : Approx S δ p
  | trans {a b c} {p : Path a b} {q : Path b c} :
      Approx S δ p → Approx S δ q → Approx S δ (p.trans q)

theorem Approx.near {p : Path x y} (h : Approx S δ p) (t : I) :
    ∃ z ∈ S, Dist.dist (p t) z ≤ δ := by
  induction h generalizing t with
  | leaf sub _ _ ha _ hh => exact ⟨_,sub ha,hh t⟩
  | trans _ _ l r =>
    rw [Path.trans_apply]
    split
    · exact l _
    · exact r _

theorem Mesh.chain (m : Mesh S δ) (arcs : ShortArcs X) (sub : C ⊆ S)
    (hC : IsPreconnected C) (hx : x ∈ C) (hy : y ∈ C)
    (P : X → Prop) (ok : ∀ a ∈ C, ∀ b, Dist.dist b a ≤ δ → P b) :
    ∃ p : Path x y, Approx S δ p ∧ ∀ t, P (p t) := by
  have init : ∃ p : Path x x, Approx S δ p ∧ ∀ t, P (p t) := by
    obtain ⟨T,_,hU,cover⟩ := m
    obtain ⟨U,h,hx'⟩ := cover x (sub hx)
    obtain ⟨su,_,cu,du⟩ := hU U h
    exact ⟨Path.refl x, .leaf su cu du hx' hx' (fun _ => du x hx' x hx'),
      fun _ => ok x hx x (du x hx' x hx')⟩
  apply m.propagate sub hC hx hy (fun z => ∃ p : Path x z, Approx S δ p ∧ ∀ t, P (p t)) init
  rintro a ha ⟨p,hp,op⟩ b _ U su cu du au bu
  obtain ⟨q,hq⟩ := arcs a b
  have close := fun t => (hq t).trans (du b bu a au)
  refine ⟨p.trans q, .trans hp (.leaf su cu du au bu close), fun t => ?_⟩
  rw [Path.trans_apply]
  split
  · exact op _
  · exact ok a ha _ (close _)

theorem Approx.refinePath (arcs : ShortArcs X) (m : Mesh S (δ / 2))
    {p : Path x y} (h : Approx S δ p) :
    ∃ q : Path x y, Approx S (δ / 2) q ∧ ∀ t, Dist.dist (p t) (q t) ≤ 3 * δ := by
  induction h with
  | @leaf a b p U su cu du au bu hp =>
    obtain ⟨q,hq,hq'⟩ := m.chain arcs su cu au bu (fun z => Dist.dist a z ≤ 2 * δ) (by
      intro w hw z hz
      have h₀ : 0 ≤ Dist.dist a w := dist_nonneg
      linarith [dist_triangle a w z, du a au w hw, dist_comm z w])
    exact ⟨q,hq,fun t => by linarith [dist_triangle (p t) a (q t), hp t, hq' t]⟩
  | trans _ _ l r =>
    obtain ⟨p,hp,ep⟩ := l
    obtain ⟨q,hq,eq⟩ := r
    refine ⟨p.trans q, .trans hp hq, fun t => ?_⟩
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact ep _
    · exact eq _

end FiniteDrawing.FiniteZero
