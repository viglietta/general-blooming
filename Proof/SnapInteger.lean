import SnapSolid

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open ExplicitNormal EffectivePlane TriangleTree.Deform Quant Grid Flat
open ExplicitFile ContinuousBlooming.Drawings

variable {α : Type}

def FlatMatch (ts : List (Triangle α)) (l : Flat.Row) :=
  (∃ t ∈ ts, ∀ v ∈ l, v.1 = t.a.2 ∨ v.1 = t.b.2 ∨ v.1 = t.c.2) ∧
  (∀ v ∈ l, v.2.2.2 = 0) ∧
  ∀ p ∈ l, ∀ q ∈ l, err p.2 q.2 = (distSq p.1 q.1 : ℝ)

theorem FlatMatch.fits {q : α → V} {ts : List (Triangle α)} {l : Flat.Row}
    (v : ∀ t ∈ ts, t.Valid q) (m : FlatMatch ts l) : Flat.Fits l := by
  obtain ⟨⟨t,a,h⟩,b,c⟩ := m
  have z := (v t a).2.2.2
  have value (i) (e : i ∈ l) : dot i.1 t.n = dot t.a.2 t.n := by
    rcases h i e with r|r|r <;> rw [r]
    · exact z.1.2.symm
    · exact z.2.2.symm
  exact ⟨⟨t.n,z.1.1,fun i hi j hj => (value i hi).trans (value j hj).symm⟩,b,c⟩

def FileFor (ts : List (Triangle α)) (q : α → V) :=
  ∀ (F : Net) (l : Flat.Row), l ∈ F → (∃ a ∈ l, ∃ b ∈ l, b.1 ≠ a.1) →
    (∀ i ∈ F, FlatMatch ts i) → (∀ i ∈ F, Accessible F l i) →
    ∃ (a : R) (t : ℝ) (M : Mesh), M.length = F.length ∧
      Nonempty (Change (data F) (meshData M) a 0 t) ∧
      General (realVec (common M) ∘ q) ∧
      ∀ r b, Integer.language r b (Integer.code (Integer.ofMesh M)) ↔ feasible (data F) r b

theorem file_for {q : α → V} {ts : List (Triangle α)}
    (v : ∀ t ∈ ts, t.Valid q)
    (u : ∀ z : ℝ, 0 < z → General (fun i => z • lift (q i))) : FileFor ts q := by
  intro F l root edge h con
  obtain ⟨a,t,M,_,card,change,yes⟩ :=
    integer_development root edge (fun i hi => (h i hi).fits v) con
  have g : 0 < (common M : ℝ) := by exact_mod_cast (writer M).1
  exact ⟨a,t,M,card,change,u _ g,yes⟩

theorem paired_integer [Fintype α] {B : ℕ} {f : α → R} {a b c d : α} {t u : Tagged α}
    (k H : ℕ) (h : ∀ i, ‖f i‖ ≤ 2^B) (hd : Four.distinct (a,b,c,d))
    (left : Branch f H a b c d t) (right : Branch f H a b c d u)
    (distinct : ([a,b,c,d] ++ t.keys ++ u.keys).Nodup)
    {K : Set (Set α)} {δ : ℝ} (small : step k ≤ δ / 4)
    (gap : Gap K f δ) (ball : BoundsBall (mesh K f)) :
    let p := costs (k+1) (Fintype.card α)
    ∃ (g q : α → V),
      let ts := panels g B p H t u a b c d
      (∀ j ∈ ts, j.Valid q) ∧ (∀ i, dist (lift (q i)) (f i) < step k) ∧
      (∀ i, Bound (capped B p H) (q i)) ∧
      BoundsBall (mesh K (lift ∘ q)) ∧ Gap K (lift ∘ q) (δ/2) ∧
      (∀ z : ℝ, 0 < z → General (fun i => z • lift (q i))) ∧ FileFor ts q := by
  obtain ⟨g,q,v,near,size,u',b',c',_⟩ := solid k H h hd left right distinct small gap ball
  exact ⟨g,q,v,near,size,b',c',u',file_for v u'⟩

#print axioms paired_integer
end SaddleMount.TrianglePair.Approx
end
