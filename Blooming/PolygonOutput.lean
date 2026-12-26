import PolygonData
import Active

noncomputable section
namespace SaddlePolygon
open FreeNet SaddleMount

variable {E V : Type} {d : Layout E V}

theorem ratMid {r i : ℝ} (hr : RatVal r) (hi : RatVal i) : RatVal (midpoint r i) := by
  unfold midpoint SaddleKin.center
  polyRat

theorem ratHingeL {r i A : ℝ} (hr : RatVal r) (hi : RatVal i) (ha : RatVal A) :
    RatLine (lineL r i A) := by
  simp only [RatLine,lineL,SaddleKin.intercept,SaddleKin.D]
  constructor <;> polyRat

theorem ratHingeR {r j B : ℝ} (hr : RatVal r) (hj : RatVal j) (hb : RatVal B) :
    RatLine (lineR r j B) := by
  simp only [RatLine,lineR,SaddleKin.intercept,SaddleKin.D]
  constructor <;> polyRat

theorem rational_sparse {ι : Type} {M H : ℝ} {tips : ι → Bool → Point}
    (hm : RatVal M) (hh : RatVal H) (ht : ∀ i b, RatPt (tips i b))
    {v : Point} (hv : v ∈ Set.range (sparseEnds M H tips)) : RatPt v := by
  rcases hv with ⟨b|⟨i,b⟩,rfl⟩
  · cases b
    · exact ⟨RatVal.zero,hh⟩
    · exact ⟨hm,hh⟩
  · exact ht i b

theorem rat_tipL {p : Pair} (hl : RatVal p.L) (hd : RatVal p.D)
    (hh : RatVal p.h) (hk : RatVal p.l) (hi : RatVal p.j)
    (hb : RationalBand p.B) (b : Bool) : RatPt (p.tipL b) := by
  obtain ⟨a,c⟩ := hb
  cases b <;> simp only [Pair.tipL,Pair.loL,Pair.hiL,Pair.cutL,Pair.g,
    Bool.false_eq_true,ite_false,ite_true,RatPt] <;> constructor <;> polyRat

theorem rat_tipR {p : Pair} (hl : RatVal p.L) (hd : RatVal p.D)
    (hh : RatVal p.h) (hk : RatVal p.k) (hi : RatVal p.i)
    (hb : RationalBand p.A) (b : Bool) : RatPt (p.tipR b) := by
  obtain ⟨a,c⟩ := hb
  cases b <;> simp only [Pair.tipR,Pair.loR,Pair.hiR,Pair.cutR,Pair.g,
    Bool.false_eq_true,ite_false,ite_true,RatPt] <;> constructor <;> polyRat

theorem rational_seedsL (q : RationalLayout d) (G : Network E V) (j₀ : V) (l : L E)
    {v : Point} (hv : v ∈ seedsL (d.build G j₀) l) : RatPt v := by
  refine rational_sparse (q.jm.plus RatVal.one) (q.r.power 6) ?_ hv
  intro k b
  have hr := q.r
  have hi := q.row l
  have hj := q.col k.val
  refine rat_tipL ?_ ?_ ?_ ?_ ?_ (box_rational G j₀ l k.val).2 b
  all_goals simp only [Layout.build,Pair.mount]; polyRat

theorem rational_seedsR (q : RationalLayout d) (G : Network E V) (j₀ : V) (k : R V)
    {v : Point} (hv : v ∈ seedsR (d.build G j₀) k) : RatPt v := by
  refine rational_sparse (q.im.plus RatVal.one) (q.r.power 6).neg ?_ hv
  intro l b
  have hr := q.r
  have hi := q.row l.val
  have hj := q.col k
  refine rat_tipR ?_ ?_ ?_ ?_ ?_ (box_rational G j₀ l.val k).1 b
  all_goals simp only [Layout.build,Pair.mount]; polyRat

theorem left_list [Fintype V] (q : RationalLayout d) (G : Network E V) (j₀ : V) (l : L E) :
    ∃ h : Slots (R V) → Point, plateL d G j₀ l = convexHull ℝ (Set.range h) ∧
      ∀ j, RatPt (h j) := by
  obtain ⟨h,eq,hv⟩ := (polygonL d G j₀ l).2
  refine ⟨h,eq,fun j => ?_⟩
  rcases hv j with a|a
  · exact rational_end (ratMid q.r (q.row l)) (ratHingeL q.r (q.row l) (q.A l)) a
  · exact rational_seedsL q G j₀ l a

theorem right_list [Fintype E] (q : RationalLayout d) (G : Network E V) (j₀ : V) (k : R V) :
    ∃ h : Slots (L E) → Point, plateR d G j₀ k = convexHull ℝ (Set.range h) ∧
      ∀ j, RatPt (h j) := by
  obtain ⟨h,eq,hv⟩ := (polygonR d G j₀ k).2
  refine ⟨h,eq,fun j => ?_⟩
  rcases hv j with a|a
  · exact rational_end (ratMid q.r (q.col k)) (ratHingeR q.r (q.col k) (q.B k)) a
  · exact rational_seedsR q G j₀ k a

def RatVec (p : SaddleKin.V) := RatVal p.x ∧ RatVal p.y ∧ RatVal p.z

namespace RatVec
open SaddleKin
variable {p q : SaddleKin.V} {c : ℝ}

theorem add (a : RatVec p) (b : RatVec q) : RatVec (SaddleKin.add p q) :=
  ⟨a.1.plus b.1,a.2.1.plus b.2.1,a.2.2.plus b.2.2⟩

theorem sub (a : RatVec p) (b : RatVec q) : RatVec (SaddleKin.sub p q) :=
  ⟨a.1.minus b.1,a.2.1.minus b.2.1,a.2.2.minus b.2.2⟩

theorem scale (a : RatVec p) (b : RatVal c) : RatVec (sm c p) :=
  ⟨b.mul a.1,b.mul a.2.1,b.mul a.2.2⟩

theorem cross (a : RatVec p) (b : RatVec q) : RatVec (SaddleKin.cross p q) := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨u,v,w⟩ := b
  simp only [RatVec,SaddleKin.cross]
  repeat' apply And.intro
  all_goals polyRat

theorem norm (a : RatVec p) : RatVal (sq p) := by
  obtain ⟨x,y,z⟩ := a
  unfold SaddleKin.sq SaddleKin.dot
  polyRat

theorem rotation {h : SaddleKin.V} (a : RatVec p) (b : RatVec q) (d : RatVec h)
    (e : RatVal c) : RatVec (turn p h c q) := by
  have sq := a.norm
  have u : RatVal (U p c) := by unfold U; polyRat
  have v : RatVal (B p c) := by unfold B; polyRat
  have x := b.sub d
  exact d.add (x.add (((a.cross x).scale u).add ((a.cross (a.cross x)).scale v)))

end RatVec

theorem rational_start (G : Network E V) (a : E → Bool) (i : Pin E V) :
    RatVal (signal (G.start a) i) := by
  classical
  rcases i with l|k
  · cases l <;> simp only [signal,readL,Network.start,Network.posed,enc]
    all_goals try split
    all_goals polyRat
  · cases k <;> simp only [signal,readR,Network.start,Network.posed,Network.selectors]
    case b j =>
      cases G.gate j <;> simp only [Gate.park] <;> (try split_ifs) <;> polyRat
    all_goals exact RatVal.zero

theorem point_left (q : RationalLayout d) (l : L E) {y z : ℝ} (hy : RatVal y) (hz : RatVal z) :
    RatVec (d.ptL l y z) := by
  have h := q.r
  have i := q.row l
  have a := q.A l
  refine ⟨?_,hy,hz⟩
  simp only [Layout.ptL,Pair.slope]
  polyRat

theorem point_right (q : RationalLayout d) (k : R V) {y z : ℝ} (hy : RatVal y) (hz : RatVal z) :
    RatVec (d.ptR k y z) := by
  have h := q.r
  have i := q.col k
  have a := q.B k
  refine ⟨hy,?_,hz⟩
  simp only [Layout.ptR,Pair.slope]
  polyRat

theorem rational_dir (q : RationalLayout d) (i : Pin E V) : RatVec (d.dir i) := by
  have h := q.r
  rcases i with l|k
  · have a := q.A l
    simp only [RatVec,Layout.dir,SaddleKin.leftD]
    repeat' apply And.intro
    all_goals polyRat
  · have b := q.B k
    simp only [RatVec,Layout.dir,SaddleKin.rightD]
    repeat' apply And.intro
    all_goals polyRat

theorem rational_chart (q : RationalLayout d) (i : Pin E V) {a : State E V} (ha : RatVal (signal a i)) :
    RatVal (d.q * signal a i) :=
  ((q.r.power 27).div (RatVal.numeral 2)).mul ha

theorem rational_pinL (q : RationalLayout d) (l : L E) : RatVec (d.pinL l) := by
  have h := q.r
  have i := q.row l
  have a := q.A l
  simp only [RatVec,Layout.pinL,SaddleKin.leftH,SaddleKin.line,SaddleKin.intercept,SaddleKin.D]
  repeat' apply And.intro
  all_goals polyRat

theorem rational_pinR (q : RationalLayout d) (k : R V) : RatVec (d.pinR k) := by
  have h := q.r
  have i := q.col k
  have a := q.B k
  simp only [RatVec,Layout.pinR,SaddleKin.rightH,SaddleKin.line,SaddleKin.intercept,SaddleKin.D]
  repeat' apply And.intro
  all_goals polyRat

variable [Fintype E] [Fintype V]

theorem rational_motion {a : State E V} (i : Pin E V) (ha : RatVal (signal a i))
    {y z : ℝ} (hy : RatVal y) (hz : RatVal z) :
    RatVec (original i y z) ∧ RatVec (moved ((rig E V).angles a) i y z) := by
  have q := rational_rig (E := E) (V := V)
  have h := rational_chart q i ha
  have b := rational_dir q i
  rcases i with l|k
  · have p := point_left q l hy hz
    exact ⟨p,b.rotation p (rational_pinL q l) h⟩
  · have p := point_right q k hy hz
    exact ⟨p,b.rotation p (rational_pinR q k) h⟩

abbrev LeafSlots : Pin E V → Type
  | .inl _ => Slots (R V)
  | .inr _ => Slots (L E)

theorem leaf_output (G : Network E V) (j₀ : V) (i : Pin E V) :
    (interior (onLeaf G j₀ i)).Nonempty ∧
    ∃ g : LeafSlots i → Point, onLeaf G j₀ i = convexHull ℝ (Set.range g) ∧
      ∀ j, RatPt (g j) ∧ RatVec (original i (g j).1 (g j).2) ∧
        ∀ a : E → Bool, RatVec (moved ((rig E V).angles (G.start a)) i (g j).1 (g j).2) := by
  have q := rational_rig (E := E) (V := V)
  have pts : ∃ g : LeafSlots i → Point, onLeaf G j₀ i = convexHull ℝ (Set.range g) ∧
      ∀ j, RatPt (g j) := by
    rcases i with l|k
    · exact left_list q G j₀ l
    · exact right_list q G j₀ k
  obtain ⟨g,eq,hg⟩ := pts
  refine ⟨?_,g,eq,?_⟩
  · rcases i with l|k
    · exact (polygonL (rig E V) G j₀ l).1
    · exact (polygonR (rig E V) G j₀ k).1
  · intro j
    have h (a : E → Bool) := rational_motion i (rational_start G a i) (hg j).1 (hg j).2
    exact ⟨hg j,(h (fun _ => true)).1,fun a => (h a).2⟩

#print axioms SaddlePolygon.rational_motion
#print axioms SaddlePolygon.leaf_output

end SaddlePolygon
