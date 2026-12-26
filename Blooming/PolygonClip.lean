import SparseCore
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace SaddlePolygon

abbrev Point := ℝ × ℝ

structure Line where
  m : ℝ
  b : ℝ

def Line.atX (f : Line) (x : ℝ) := f.m*x+f.b
def Line.graph (f : Line) (s x : ℝ) : Point := (x,s*f.atX x)

variable {I : Type} {s M E : ℝ} {f : I → Line}

def clipped (s M E : ℝ) (f : I → Line) : Set Point :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ M ∧ s*p.2 ≤ E ∧ ∀ i, (f i).atX p.1 ≤ s*p.2}

structure Valid (s M E : ℝ) (f : I → Line) : Prop where
  sign : s*s = 1
  wide : 0 < M
  tall : 0 < E
  slack : ∀ i x, 0 ≤ x → x ≤ M → (f i).atX x ≤ E/2

theorem Valid.convex (_D : Valid s M E f) : Convex ℝ (clipped s M E f) := by
  rintro ⟨x,y⟩ ⟨lx,hx,hy,hf⟩ ⟨u,v⟩ ⟨lu,hu,hv,hg⟩ a b ha hb hab
  change 0 ≤ a*x+b*u ∧ a*x+b*u ≤ M ∧ s*(a*y+b*v) ≤ E ∧ ∀ i, _ ≤ s*(a*y+b*v)
  refine ⟨add_nonneg (mul_nonneg ha lx) (mul_nonneg hb lu),
    SaddleMount.Pair.blend_le hx hu ha hb hab,?_,?_⟩
  · rw [show s*(a*y+b*v) = a*(s*y)+b*(s*v) by ring]
    exact SaddleMount.Pair.blend_le hy hv ha hb hab
  · intro i
    change (f i).atX (a*x+b*u) ≤ _
    have h := mul_le_mul_of_nonneg_left (hf i) ha
    have k := mul_le_mul_of_nonneg_left (hg i) hb
    simp only [Line.atX] at h k ⊢
    linarith only [h,k,congrArg (· * (f i).b) hab]

def rectangle (s M E : ℝ) : Set Point :=
  {p | 0 < p.1 ∧ p.1 < M ∧ E/2 < s*p.2 ∧ s*p.2 < E}

theorem rectangle_open (s M E : ℝ) : IsOpen (rectangle s M E) := by
  simp only [rectangle,Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)))

theorem Valid.inside (D : Valid s M E f) :
    rectangle s M E ⊆ interior (clipped s M E f) := by
  apply interior_maximal _ (rectangle_open _ _ _)
  rintro p ⟨a,b,c,d⟩
  exact ⟨a.le,b.le,d.le,fun i => (D.slack i _ a.le b.le).trans c.le⟩

theorem Valid.center (D : Valid s M E f) : (M/2,s*(3*E/4)) ∈ interior (clipped s M E f) := by
  apply D.inside
  simp only [rectangle,Set.mem_ofPred_eq,← mul_assoc,D.sign,one_mul]
  exact ⟨by linarith [D.wide],by linarith [D.wide],by linarith [D.tall],by linarith [D.tall]⟩

def active (M : ℝ) (f : I → Line) (i : I) : Set ℝ :=
  Set.Icc 0 M ∩ {x | ∀ j, (f j).atX x ≤ (f i).atX x}

theorem compact_active (M : ℝ) (f : I → Line) (i : I) : IsCompact (active M f i) := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (by unfold Line.atX; fun_prop)
    (by unfold Line.atX; fun_prop)

def endpoint (M : ℝ) (f : I → Line) (i : I) (x : ℝ) : Prop :=
  IsLeast (active M f i) x ∨ IsGreatest (active M f i) x

theorem weighted {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ u*a+v*b = x := by
  rcases (ha.trans hb).eq_or_lt with eq|lt
  · exact ⟨1,0,zero_le_one,le_rfl,by ring,by linarith⟩
  have h := sub_pos.mpr lt
  exact ⟨(b-x)/(b-a),(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hb) h.le,
    div_nonneg (sub_nonneg.mpr ha) h.le,by field_simp; ring,by field_simp; ring⟩

theorem graph_between {C : Set Point} (conv : Convex ℝ C) {g : Line} {x a b : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (h1 : g.graph s a ∈ C) (h2 : g.graph s b ∈ C) :
    g.graph s x ∈ C := by
  obtain ⟨u,v,hu,hv,h,e⟩ := weighted ha hb
  have eq : g.graph s x = u • g.graph s a + v • g.graph s b := by
    rw [← e]
    apply Prod.ext
    · rfl
    · simp only [Line.graph,Line.atX,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      linarith only [congrArg (· * (s*g.b)) h]
  rw [eq]
  exact conv h1 h2 hu hv h

theorem vertical_between {C : Set Point} (conv : Convex ℝ C) {x a b y : ℝ}
    (hs : s*s=1) (ha : a ≤ s*y) (hb : s*y ≤ b)
    (h1 : (x,s*a) ∈ C) (h2 : (x,s*b) ∈ C) : (x,y) ∈ C := by
  obtain ⟨u,v,hu,hv,h,e⟩ := weighted ha hb
  have eq : (x,y) = u • (x,s*a) + v • (x,s*b) := by
    apply Prod.ext
    · change x = u*x+v*x
      linarith only [congrArg (· * x) h]
    · change y = u*(s*a)+v*(s*b)
      linarith only [congrArg (· * s) e,congrArg (· * y) hs]
  rw [eq]
  exact conv h1 h2 hu hv h

abbrev Index (I : Type) := Bool ⊕ I × Bool

def Listed (s M E : ℝ) (f : I → Line) (p : Point) : Prop :=
  p = (0,s*E) ∨ p = (M,s*E) ∨ ∃ i x, endpoint M f i x ∧ p = (f i).graph s x

theorem Valid.finiteHull [Fintype I] [Nonempty I] (D : Valid s M E f) :
    ∃ g : Index I → Point, clipped s M E f = convexHull ℝ (Set.range g) ∧
      ∀ j, Listed s M E f (g j) := by
  classical
  let A := active M f
  have interval (i : I) (h : (A i).Nonempty) :
      ∃ a b, IsLeast (A i) a ∧ IsGreatest (A i) b := by
    obtain ⟨a,ha⟩ := (compact_active M f i).exists_isLeast h
    obtain ⟨b,hb⟩ := (compact_active M f i).exists_isGreatest h
    exact ⟨a,b,ha,hb⟩
  choose a b bounds using interval
  let g : Index I → Point
    | .inl false => (0,s*E)
    | .inl true => (M,s*E)
    | .inr (i,c) => if h : (A i).Nonempty then
        (f i).graph s (if c then b i h else a i h) else (0,s*E)
  have listed : ∀ j, Listed s M E f (g j) := by
    rintro (c|⟨i,c⟩)
    · cases c
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · by_cases h : (A i).Nonempty
      · refine Or.inr (Or.inr ⟨i,if c then b i h else a i h,?_,by simp [g,h]⟩)
        cases c
        · exact Or.inl (bounds i h).1
        · exact Or.inr (bounds i h).2
      · exact Or.inl (by simp [g,h])
  have top (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ M) : (x,s*E) ∈ clipped s M E f := by
    simp only [clipped,Set.mem_ofPred_eq,← mul_assoc,D.sign,one_mul]
    exact ⟨lo,hi,le_rfl,fun i => by linarith [D.slack i x lo hi,D.tall]⟩
  refine ⟨g,Set.Subset.antisymm ?_ (convexHull_min ?_ D.convex),listed⟩
  · rintro ⟨x,y⟩ ⟨hx,hx',hy,h⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => (f j).atX x)
      Finset.univ_nonempty
    have mem : x ∈ A i := ⟨⟨hx,hx'⟩,fun j => hi j (Finset.mem_univ _)⟩
    have ne : (A i).Nonempty := ⟨x,mem⟩
    have cg := convex_convexHull ℝ (Set.range g)
    have gen (j : Index I) := subset_convexHull ℝ (Set.range g) (Set.mem_range_self j)
    refine vertical_between cg D.sign (h i) hy ?_ ?_
    · refine graph_between cg ((bounds i ne).1.2 mem) ((bounds i ne).2.2 mem) ?_ ?_
      · simpa [g,ne] using gen (.inr (i,false))
      · simpa [g,ne] using gen (.inr (i,true))
    · simpa [Line.graph,Line.atX] using graph_between cg (g := ⟨0,E⟩) (s := s) hx hx'
        (by simpa [Line.graph,Line.atX] using gen (.inl false))
        (by simpa [Line.graph,Line.atX] using gen (.inl true))
  · rintro _ ⟨j,rfl⟩
    rcases listed j with eq | eq | ⟨i,x,h,eq⟩
    · rw [eq]; exact top 0 le_rfl D.wide.le
    · rw [eq]; exact top M D.wide.le le_rfl
    have mem : x ∈ A i := h.elim And.left And.left
    rw [eq]
    simp only [clipped,Set.mem_ofPred_eq,Line.graph,← mul_assoc,D.sign,one_mul]
    exact ⟨mem.1.1,mem.1.2,by linarith [D.slack i x mem.1.1 mem.1.2,D.tall],mem.2⟩

def hinge (c : ℝ) (g : Line) : Set Point :=
  {p | |p.1-c| ≤ 1/2 ∧ p.2 = g.atX p.1}

def ends (c : ℝ) (g : Line) (b : Bool) := g.graph 1 (if b then c+1/2 else c-1/2)

theorem hinge_generators (c : ℝ) (g : Line) :
    Set.range (ends c g) ⊆ hinge c g ∧ hinge c g ⊆ convexHull ℝ (Set.range (ends c g)) := by
  constructor
  · rintro _ ⟨b,rfl⟩
    cases b <;> simp [ends,Line.graph,hinge,abs_le] <;> constructor! <;> linarith
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change |x-c| ≤ 1/2 at hx
    have gen (b : Bool) := subset_convexHull ℝ (Set.range (ends c g)) (Set.mem_range_self b)
    have h := graph_between (convex_convexHull ℝ (Set.range (ends c g))) (g := g)
      (s := 1) (x := x) (a := c-1/2) (b := c+1/2)
      (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx]) (gen false) (gen true)
    change y = g.atX x at hy
    rw [hy]
    simpa [Line.graph] using h

abbrev PlateIndex (I : Type) := Bool ⊕ Index I

theorem Valid.plate [Fintype I] [Nonempty I] (D : Valid s M E f) (c : ℝ) (g : Line) :
    let P := convexHull ℝ (hinge c g ∪ clipped s M E f)
    (M/2,s*(3*E/4)) ∈ interior P ∧
    ∃ h : PlateIndex I → Point, P = convexHull ℝ (Set.range h) ∧
      ∀ j, h j ∈ Set.range (ends c g) ∨ Listed s M E f (h j) := by
  intro P
  obtain ⟨h,eq,hl⟩ := D.finiteHull
  let a := ends c g
  obtain ⟨ha,hb⟩ := hinge_generators c g
  refine ⟨interior_mono (show clipped s M E f ⊆ P from
    (Set.subset_union_right).trans (subset_convexHull ℝ _)) D.center,
    Sum.elim a h,?_,?_⟩
  · have u : Set.range (Sum.elim a h) = Set.range a ∪ Set.range h := by
      ext x
      constructor
      · rintro ⟨i|j,rfl⟩
        · exact Or.inl ⟨i,rfl⟩
        · exact Or.inr ⟨j,rfl⟩
      · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
        · exact ⟨.inl i,rfl⟩
        · exact ⟨.inr j,rfl⟩
    unfold P
    rw [u,eq,convexHull_convexHull_union_right]
    apply Set.Subset.antisymm _ (convexHull_mono (Set.union_subset_union_left _ ha))
    apply convexHull_min _ (convex_convexHull _ _)
    exact Set.union_subset (hb.trans (convexHull_mono Set.subset_union_left))
      (Set.subset_union_right.trans (subset_convexHull ℝ _))
  · rintro (i|j)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr (hl j)

#print axioms SaddlePolygon.Valid.finiteHull
#print axioms SaddlePolygon.Valid.plate

end SaddlePolygon
