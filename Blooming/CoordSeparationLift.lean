import CoordSeparation

noncomputable section
namespace FiniteDrawing.Separation
open SaddleShell Set
variable {ι : Type*} {a y : ι → Point} {p q x z : Point}

theorem range_iff [Finite ι] (a : ι → Point) (p : Point) :
    p ∈ convexHull ℝ (range a) ↔
      ∀ c : Point, ∀ b : ℝ, (∀ i, 0 ≤ eval c b (a i)) → 0 ≤ eval c b p := by
  rw [mem_iff (finite_range a)]
  simp only [forall_mem_range]

def Graph (a y : ι → Point) (p x : Point) :=
  ∀ c d : Point, ∀ b : ℝ, (∀ i, 0 ≤ eval c b (a i) + eval d 0 (y i)) →
    0 ≤ eval c b p + eval d 0 x

theorem Graph.fst [Finite ι] (h : Graph a y p x) : p ∈ convexHull ℝ (range a) := by
  rw [range_iff]
  intro c b h0
  simpa [eval] using h c 0 b (fun i => by simpa [eval] using h0 i)

private theorem combine {r s : ℝ} (hrs : r+s = 1) (c : Point) (b : ℝ) (p q : Point) :
    eval c b (r • p + s • q) = r*eval c b p + s*eval c b q := by
  simp only [eval,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -b*hrs

theorem Graph.combine {r s : ℝ} (hp : Graph a y p x) (hq : Graph a y q z)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1) :
    Graph a y (r • p + s • q) (r • x + s • z) := by
  intro c d b hh
  rw [Separation.combine hrs,Separation.combine hrs]
  linarith [mul_nonneg hr (hp c d b hh),mul_nonneg hs (hq c d b hh)]

private def Strong (a y : ι → Point) (p x : Point) :=
  ∀ q z : Point, (∀ i, sqDist z (y i) = sqDist q (a i)) → sqDist z x = sqDist q p

private theorem Strong.lift (h : Strong a y p x)
    (rigid : ∀ i j, sqDist (y i) (y j) = sqDist (a i) (a j)) :
    ∀ i, sqDist x (y i) = sqDist p (a i) := by
  intro i
  rw [Corner.symmetry x,Corner.symmetry p]
  exact h _ _ (rigid i)

private theorem has_strong (rigid : ∀ i j, sqDist (y i) (y j) = sqDist (a i) (a j))
    (hp : p ∈ convexHull ℝ (range a)) : ∃ x, Strong a y p x ∧ Graph a y p x := by
  let A := {p : Point | ∃ x, Strong a y p x ∧ Graph a y p x}
  have sub : range a ⊆ A := by
    rintro _ ⟨i,rfl⟩
    exact ⟨y i,fun _ _ h => h i,fun _ _ _ h => h i⟩
  have cv : Convex ℝ A := by
    rintro p ⟨x,hx,ax⟩ q ⟨z,hz,az⟩ r s hr hs hrs
    refine ⟨r • x + s • z,?_,ax.combine az hr hs hrs⟩
    intro u v hv
    rw [variance _ _ _ hrs,variance p q _ hrs,hx _ _ hv,hz _ _ hv,hz _ _ (hx.lift rigid)]
  exact convexHull_min sub cv hp

theorem graph_of_lift (rigid : ∀ i j, sqDist (y i) (y j) = sqDist (a i) (a j))
    (hp : p ∈ convexHull ℝ (range a))
    (lift : ∀ i, sqDist x (y i) = sqDist p (a i)) : Graph a y p x := by
  obtain ⟨z,hz,h⟩ := has_strong rigid hp
  rw [equal ((hz p x lift).trans (by simp [sqDist]))]
  exact h

theorem Graph.zero (g : Graph a y p x) (c d : Point) (b : ℝ)
    (h : ∀ i, eval c b (a i) + eval d 0 (y i) = 0) : eval c b p + eval d 0 x = 0 := by
  have opp (u v : Point) : eval (-c) (-b) u + eval (-d) 0 v =
      -(eval c b u + eval d 0 v) := by
    simp only [eval,Prod.fst_neg,Prod.snd_neg]
    ring
  refine le_antisymm ?_ (g c d b (fun i => (h i).ge))
  have hn := g (-c) (-d) (-b) (fun i => by rw [opp,h i,neg_zero])
  rw [opp] at hn
  exact neg_nonneg.mp hn

private def pair (u v a : Point) := eval (u-a) 0 (v-a)

private theorem pair_symm (u v a : Point) : pair u v a = pair v u a := by
  simp only [pair,eval,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem pair_eq (u v a : Point) :
    2 * pair u v a = sqDist u a + sqDist v a - sqDist u v := by
  simp only [pair,eval,sqDist,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem extend_pair {u v : Point} (g : Graph a y p x)
    (h : ∀ i, pair q (a i) u = pair z (y i) v) : pair q p u = pair z x v := by
  let c := q-u
  let d := v-z
  let b := -(eval c 0 u + eval d 0 v)
  have form (r s : Point) : eval c b r + eval d 0 s = pair q r u - pair z s v := by
    simp only [b,c,d,eval,pair,Prod.fst_sub,Prod.snd_sub]
    ring
  exact sub_eq_zero.mp ((form p x).symm.trans
    (g.zero c d b (fun i => by rw [form,h i,sub_self])))

theorem Graph.lift (g : Graph a y p x)
    (rigid : ∀ i j, sqDist (y i) (y j) = sqDist (a i) (a j)) :
    ∀ i, sqDist x (y i) = sqDist p (a i) := by
  intro i
  have eq : pair p p (a i) = pair x x (y i) := by
    apply extend_pair g
    intro j
    rw [pair_symm p,pair_symm x]
    apply extend_pair g
    intro k
    have h := pair_eq (y j) (y k) (y i)
    rw [rigid,rigid,rigid] at h
    linarith [pair_eq (a j) (a k) (a i)]
  rw [← mul_right_inj' (show (2:ℝ) ≠ 0 by norm_num)] at eq
  rw [pair_eq,pair_eq,show sqDist p p = 0 by simp [sqDist],
    show sqDist x x = 0 by simp [sqDist]] at eq
  linarith

theorem graph_iff [Finite ι] (rigid : ∀ i j, sqDist (y i) (y j) = sqDist (a i) (a j)) :
    Graph a y p x ↔ p ∈ convexHull ℝ (range a) ∧
      ∀ i, sqDist x (y i) = sqDist p (a i) :=
  ⟨fun h => ⟨h.fst,h.lift rigid⟩,fun h => graph_of_lift rigid h.1 h.2⟩

#print axioms graph_iff
end FiniteDrawing.Separation
