import BitGridLines

namespace FreeNet.BitGrid
open SaddlePolygon SaddleMount

def PointBound (b : ℕ) (p : Point) := Height b p.1 ∧ Height b p.2
def ptCost (b : ℕ) := 6*lineCost b+3

theorem listed_height {I : Type} [Finite I] {f : I → Line} {s M E : ℝ} {b : ℕ}
    (hs : Height 0 s) (hm : Height (b+1) M) (he : Height (b*6) E)
    (hf : ∀ i, LineBound (lineCost b) (f i)) {v : Point} (hv : Listed s M E f v) :
    PointBound (ptCost b) v := by
  rcases hv with rfl|rfl|⟨i,x,hx,rfl⟩
  · exact ⟨Height.zero.mono (Nat.zero_le _),(hs.mul he).mono (by unfold ptCost lineCost; omega)⟩
  · exact ⟨hm.mono (by unfold ptCost lineCost; omega),
      (hs.mul he).mono (by unfold ptCost lineCost; omega)⟩
  have q : Height (4*lineCost b+2) x := by
    rcases break_at hx with rfl|rfl|⟨j,_,rfl⟩
    · exact Height.zero.mono (Nat.zero_le _)
    · exact hm.mono (by unfold lineCost; omega)
    · exact (((hf j).2.sub (hf i).2).div ((hf i).1.sub (hf j).1)).mono (by omega)
  exact ⟨q.mono (by unfold ptCost; omega),
    (hs.mul (((hf i).1.mul q).add (hf i).2)).mono (by unfold ptCost; omega)⟩

theorem end_height {c : ℝ} {g : Line} {b : ℕ} (hc : Height (lineCost b) c)
    (hg : LineBound (lineCost b) g) {v : Point} (hv : v ∈ Set.range (ends c g)) :
    PointBound (ptCost b) v := by
  obtain ⟨a,rfl⟩ := hv
  obtain ⟨x,y⟩ := hg
  cases a <;> simp only [ends,Bool.false_eq_true,ite_false,ite_true,
    PointBound,Line.graph,Line.atX,ptCost] <;> constructor <;> heightCalc

theorem mid_height {r i : ℝ} {b : ℕ} (hr : Height b r) (hi : Height b i) :
    Height (lineCost b) (SaddlePolygon.midpoint r i) := by
  unfold SaddlePolygon.midpoint SaddleKin.center lineCost
  heightCalc

theorem lineL_height {r i A : ℝ} {b : ℕ} (hr : Height b r) (hi : Height b i)
    (ha : Height b A) : LineBound (lineCost b) (lineL r i A) := by
  simp only [LineBound,lineL,SaddleKin.intercept,SaddleKin.D,lineCost]
  constructor <;> heightCalc

theorem lineR_height {r i A : ℝ} {b : ℕ} (hr : Height b r) (hi : Height b i)
    (ha : Height b A) : LineBound (lineCost b) (lineR r i A) := by
  simp only [LineBound,lineR,SaddleKin.intercept,SaddleKin.D,lineCost]
  constructor <;> heightCalc

theorem sparse_height {ι : Type} {M H : ℝ} {tips : ι → Bool → Point} {b : ℕ}
    (hm : Height (b+1) M) (hh : Height (b*6) H)
    (ht : ∀ i c, PointBound (ptCost b) (tips i c)) {v : Point}
    (hv : v ∈ Set.range (sparseEnds M H tips)) : PointBound (ptCost b) v := by
  rcases hv with ⟨c|⟨i,c⟩,rfl⟩
  · have k := hh.mono (show b*6 ≤ ptCost b by unfold ptCost lineCost; omega)
    cases c
    · exact ⟨Height.zero.mono (Nat.zero_le _),k⟩
    · exact ⟨hm.mono (by unfold ptCost lineCost; omega),k⟩
  · exact ht i c

theorem tipL_height {b : ℕ} {p : Pair} (hl : Height (b*20) p.L)
    (hd : Height (b*24) p.D) (hh : Height (24*b+1) p.h) (hk : Height (21*b+1) p.l)
    (hi : Height b p.j) (hb : SmallBand p.B) (c : Bool) :
    PointBound (ptCost b) (p.tipL c) := by
  have h64 : Height 64 64 := Height.numeral 64
  obtain ⟨a,t⟩ := hb
  cases c <;> simp only [Pair.tipL,Pair.loL,Pair.hiL,Pair.cutL,Pair.g,
    Bool.false_eq_true,ite_false,ite_true,PointBound,ptCost,lineCost] <;>
    constructor <;> heightCalc

theorem tipR_height {b : ℕ} {p : Pair} (hl : Height (b*20) p.L)
    (hd : Height (b*24) p.D) (hh : Height (24*b+1) p.h) (hk : Height (21*b+1) p.k)
    (hi : Height b p.i) (hb : SmallBand p.A) (c : Bool) :
    PointBound (ptCost b) (p.tipR c) := by
  have h64 : Height 64 64 := Height.numeral 64
  obtain ⟨a,t⟩ := hb
  cases c <;> simp only [Pair.tipR,Pair.loR,Pair.hiR,Pair.cutR,Pair.g,
    Bool.false_eq_true,ite_false,ite_true,PointBound,ptCost,lineCost] <;>
    constructor <;> heightCalc

variable {E F : Type} [Fintype E] [Fintype F]

theorem seedsL_height (G : Network E F) (j₀ : F) (l : L E) {v : Point}
    (hv : v ∈ seedsL ((rig E F).build G j₀) l) :
    PointBound (ptCost (cost E F)) v := by
  have hr : Height (cost E F) (rig E F).r := scalar
  refine sparse_height (jm_height.add Height.one) (hr.pow 6) ?_ hv
  intro k c
  have hi := row_height (F:=F) l
  have hj := col_height (E:=E) k.val
  refine tipL_height ?_ ?_ ?_ ?_ ?_ (box_height G j₀ l k.val).2 c
  all_goals simp only [Layout.build,Pair.mount]; heightCalc

theorem seedsR_height (G : Network E F) (j₀ : F) (k : R F) {v : Point}
    (hv : v ∈ seedsR ((rig E F).build G j₀) k) :
    PointBound (ptCost (cost E F)) v := by
  have hr : Height (cost E F) (rig E F).r := scalar
  refine sparse_height (im_height.add Height.one) (hr.pow 6).neg ?_ hv
  intro l c
  have hi := row_height (F:=F) l.val
  have hj := col_height (E:=E) k
  refine tipR_height ?_ ?_ ?_ ?_ ?_ (box_height G j₀ l.val k).1 c
  all_goals simp only [Layout.build,Pair.mount]; heightCalc

theorem leaf_height (G : Network E F) (j₀ : F) (i : Pin E F) :
    ∃ g : LeafSlots i → Point, onLeaf G j₀ i = convexHull ℝ (Set.range g) ∧
      ∀ j, PointBound (ptCost (cost E F)) (g j) := by
  have hr : Height (cost E F) (rig E F).r := scalar
  rcases i with l|k
  · have hi := row_height (F:=F) l
    obtain ⟨h,eq,hv⟩ := (polygonL (rig E F) G j₀ l).2
    refine ⟨h,eq,fun j => ?_⟩
    rcases hv j with a|a
    · exact end_height (mid_height hr hi) (lineL_height hr hi (coeffL l)) a
    · exact seedsL_height G j₀ l a
  · have hi := col_height (E:=E) k
    obtain ⟨h,eq,hv⟩ := (polygonR (rig E F) G j₀ k).2
    refine ⟨h,eq,fun j => ?_⟩
    rcases hv j with a|a
    · exact end_height (mid_height hr hi) (lineR_height hr hi (coeffR k)) a
    · exact seedsR_height G j₀ k a

end FreeNet.BitGrid
#print axioms FreeNet.BitGrid.leaf_height
