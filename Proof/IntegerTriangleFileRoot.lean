import IntegerTriangleFilePath
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open SaddleShell (Point Placement sqDist)
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Growth.Cover Casing
open SaddleMount.TrianglePair.Approx
open SaddleMount.ExplicitNormal
variable {k : ℕ} (I : SingleCut.Instance k)

def material (Q : Points I) (i : Skin I) (c : Corner) := Q (sewn I i c)

def vertical (n : V) (p : V) : V :=
  (p.1,n.2.2*p.2.1+(-n.2.1)*p.2.2,n.2.2*p.2.2-(-n.2.1)*p.2.1)

def emit (q : Skin I → Corner → V) (n : Skin I → V) (i : Skin I) (c : Corner) :=
  vertical (n (repairedNet I).root) (q i c)

variable {Q : Points I} {n : Skin I → V}

theorem metric (Q : Points I) (x y : Casing.Site I) :
    (distSq (Q x) (Q y) : ℝ) = sqDist (locatedAt I Q x) (locatedAt I Q y) := by
  rw [← printed_sq I,print_dist]
  simp [lift,sqDist,distSq,dot,pow_two]

theorem read_faces (h : ∀ i, (indexed I Q i (n i)).Valid Q) :
    AlignedPages (material I Q) n (triangles I (locatedAt I Q)) := by
  intro i t
  have e (c : Corner) : c.get (triangles I (locatedAt I Q) i) = locatedAt I Q (sewn I i c) := by
    cases c <;> rfl
  apply Page.atPage
  · exact all_corners I (h i) (t .hi) (t .lo) (t .apex)
  all_goals
    simp only [sort,page,material,e]
    exact metric I Q _ _

def level (n : V) := (n.2.2:ℝ)^2 + ((-n.2.1:ℚ):ℝ)^2 = 1

theorem root_axis {Y W : ℝ} (mark : Preserved I Q Y W)
    (h : ∀ i, (indexed I Q i (n i)).Valid Q) :
    let j := (repairedNet I).root
    level (n j) ∧ ∀ c, (vertical (n j) (material I Q j c)).2.2 = 0 := by
  intro j
  have l : Set.range (sewn I j) = Prod.mk false '' {lowID I,highID I,westID I} := by
    rw [← left_labels]
    exact cover_face I (center I false) false
  have a : (false,lowID I) ∈ Set.range (sewn I j) := by rw [l]; exact ⟨_,Or.inl rfl,rfl⟩
  have d : (false,highID I) ∈ Set.range (sewn I j) := by rw [l]; exact ⟨_,Or.inr (Or.inl rfl),rfl⟩
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := d
  obtain ⟨_,_,a,b,_,_,_,_,_,_,hab,_,_,ha,hb,_⟩ := mark
  let z := n j
  have w (c : Corner) : SaddleMount.TrianglePair.Seed (Q (sewn I j u)) (Q (sewn I j c)) z :=
    (all_corners I (h j) u c c).1
  have e := (w v).2
  rw [hu,hv,ha,hb] at e
  simp only [dot,SaddleMount.TrianglePair.start,zero_mul,add_zero] at e
  have x : z.1 = 0 := (mul_eq_mul_right_iff.mp e).resolve_left hab.ne
  constructor
  · have s := (w v).1
    simp only [dot,x,zero_mul,zero_add] at s
    change level z
    rw [level,← Rat.cast_pow,← Rat.cast_pow,← Rat.cast_add]
    suffices z.2.2^2 + (-z.2.1)^2 = 1 by rw [this,Rat.cast_one]
    simpa only [pow_two,neg_mul_neg,add_comm] using s
  intro c
  have s := (w c).2
  rw [hu,ha] at s
  simp [dot,x,SaddleMount.TrianglePair.start] at s
  change (vertical z (Q (sewn I j c))).2.2 = 0
  simp only [vertical]
  linarith only [s]

def turntable {n : V} (h : level n) : Repaired.Frame :=
  (axis I).thenMap (upright (n.2.2:ℝ) ((-n.2.1:ℚ):ℝ) h)

def placement {n : V} (h : level n) : Placement where
  f := (turntable I h).f
  rigid := by
    intro p q
    rw [Frame.sq]
    change (1:ℝ) * 1 * sqDist p q = _
    simp
  cont := (turntable I h).f.continuous
  affine := (turntable I h).mix

theorem start {n : Skin I → V} (h : level (n (repairedNet I).root)) (Q : Points I)
    (i : Skin I) (c : Corner) :
    lift (emit I (material I Q) n i c) =
      (turntable I h).f (c.get (triangles I (locatedAt I Q) i)) := by
  let u := n (repairedNet I).root
  have e : c.get (triangles I (locatedAt I Q) i) = locatedAt I Q (sewn I i c) := by
    cases c <;> rfl
  rw [e]
  change lift (vertical u _) = tipTurn (u.2.2:ℝ) ((-u.2.1:ℚ):ℝ)
    (Attach.AxisChart.forward (system I) (Attach.AxisChart.backward (system I) _))
  rw [Attach.AxisChart.read_back]
  simp [vertical,tipTurn,lift,material]

end TriangleTree.Book.Jacket.Repaired.Transfer
end
