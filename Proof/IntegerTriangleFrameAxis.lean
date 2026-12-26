import IntegerTriangleFrameSpace
import AxisLocated
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open SaddleShell FiniteDrawing Set
open TriangleTree.SmallTest TriangleTree.SmallTest.Drawing
open Blade.Joint (starts)
open scoped Classical
set_option maxHeartbeats 510000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open SaddleMount.ExplicitNormal (V)
open SaddleMount.EffectivePlane (lift)
open SaddleMount.TrianglePair.Approx
open TriangleTree.Blade.Joint (Corner)
open Development Development.Reader
open Attach.AxisChart
variable {k : ℕ} (I : SingleCut.Instance k)

def axis : Frame where
  f := changeBasis (system I)
  k := 1
  pos := zero_lt_one
  sq := by
    intro p q
    rw [one_mul]
    exact square (system I) p q
  blend := by
    intro a b e x y
    change forward (system I) _ = a • forward (system I) _ + b • forward (system I) _
    rw [lin,lin _ x,lin _ y,map_add,map_smul,map_smul,smul_add,smul_add]
    have h := congrArg (fun t : ℝ => t • forward (system I) 0) e
    simp only [add_smul,one_smul] at h
    conv_lhs => rhs; rw [← h]
    abel

def tipTurn (c s : ℝ) (p : Point) : Point := (p.1,c*p.2.1+s*p.2.2,c*p.2.2-s*p.2.1)

theorem tip_cont (c s : ℝ) : Continuous (tipTurn c s) := by
  unfold tipTurn
  fun_prop

theorem tip_inverse (c s : ℝ) (e : c^2 + s^2 = 1) (p : Point) :
    tipTurn c (-s) (tipTurn c s p) = p := by
  ext <;> simp only [tipTurn]
  · linear_combination p.2.1 * e
  linear_combination p.2.2 * e

def upright (c s : ℝ) (e : c^2 + s^2 = 1) : Frame where
  f :=
    { toFun := tipTurn c s
      invFun := tipTurn c (-s)
      left_inv := tip_inverse c s e
      right_inv := by
        intro p
        simpa only [neg_neg] using tip_inverse c (-s) (by simpa using e) p
      continuous_toFun := tip_cont _ _
      continuous_invFun := tip_cont _ _ }
  k := 1
  pos := zero_lt_one
  sq := by
    intro x y
    change sqDist (tipTurn c s x) (tipTurn c s y) = 1 * sqDist x y
    simp only [tipTurn,sqDist]
    linear_combination ((x.2.1-y.2.1)^2+(x.2.2-y.2.2)^2) * e
  blend := by
    intro a b _ x y
    change tipTurn c s _ = a • tipTurn c s x + b • tipTurn c s y
    ext <;> simp [tipTurn] <;> ring

def printed : Frame :=
  (axis I).thenMap (upright (Real.cos (angle I)) (Real.sin (angle I)) (Real.cos_sq_add_sin_sq _))

theorem printed_sq (p q : Point) : sqDist ((printed I).f p) ((printed I).f q) = sqDist p q := by
  rw [Frame.sq]
  change (1:ℝ) * 1 * sqDist p q = _
  simp

theorem print_read (Q : Points I) (x : Site I) :
    (printed I).f (locatedAt I Q x) =
      tipTurn (Real.cos (angle I)) (Real.sin (angle I)) (lift (Q x)) := by
  change tipTurn _ _ (forward (system I) (backward (system I) (lift (Q x)))) = _
  rw [read_back]

theorem print_dist (Q : Points I) (x y : Site I) :
    sqDist ((printed I).f (locatedAt I Q x)) ((printed I).f (locatedAt I Q y)) =
      sqDist (lift (Q x)) (lift (Q y)) := by
  rw [printed_sq,← square (system I)]
  simp only [locatedAt,Function.comp_apply,read_back]

theorem printed_rational {Q : Points I} {Y W : ℝ} (m : Preserved I Q Y W)
    (i : Skin I) (v : Corner) :
    ∃ x : V, lift x = (printed I).f (v.get (triangles I (locatedAt I Q) i)) := by
  obtain ⟨s,c,_,_,_,_,_,_,hs,hc,_⟩ := m
  have e : v.get (triangles I (locatedAt I Q) i) = locatedAt I Q (sewn I i v) := by
    cases v <;> rfl
  let p := Q (sewn I i v)
  rw [e,print_read,hc,hs]
  exact ⟨(p.1,c*p.2.1+s*p.2.2,c*p.2.2-s*p.2.1),by simp [lift,p,tipTurn]⟩

theorem root_label : (repairedNet I).root = Rim.top (center I false) := by
  rfl

theorem print_root {Q : Points I} {Y W : ℝ} (m : Preserved I Q Y W)
    (v : Corner) :
    ((printed I).f (v.get (triangles I (locatedAt I Q) (repairedNet I).root))).2.2 = 0 := by
  obtain ⟨s,c,a,b,x,y,_,_,hs,hc,_,_,_,f,g,l,_⟩ := m
  rw [root_label]
  let j : Skin I := Rim.top (center I false)
  have e : v.get (triangles I (locatedAt I Q) j) = locatedAt I Q (sewn I j v) := by
    cases v <;> rfl
  have h : sewn I j v ∈ range (sewn I (if false then Rim.bottom (center I false)
      else Rim.top (center I false))) := ⟨v,rfl⟩
  rw [cover_face,left_labels] at h
  rw [e,print_read,hc,hs]
  rcases h with ⟨_,(rfl|rfl|rfl),u⟩
  · rw [← u,f]; simp [tipTurn,lift,SaddleMount.TrianglePair.start]
  · rw [← u,g]; simp [tipTurn,lift,SaddleMount.TrianglePair.start]
  rw [← u,l]
  simp [tipTurn,lift,SaddleMount.TrianglePair.inPage]
  ring

end TriangleTree.Book.Jacket.Repaired
end
