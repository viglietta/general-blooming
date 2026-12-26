import DividerSpineDock
import DividerPoseSafeTogether

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddlePolygon
open DividerTree (Support)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

abbrev Tile (I : SingleCut.Instance n) := DividerTree.Panel (groups I) (Blade I)

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D) {q : Blade I → ℝ}

namespace Front

theorem allowedL (h : Stage Z S q) (l : Row I) :
    Allows .left ((Z.board S).row l) (q (.inl l)) := by
  have G := soundL Z S l
  rcases h with ⟨p,h,rfl⟩|h
  · have e := G.interval (small_dial S.left.toSmall h (.inl l))
    exact ⟨e.1,e.2.le⟩
  refine ⟨?_,(h.span (.inl l)).2⟩
  have pr := S.left.pos
  exact (G.interval (small_five S.left.toSmall)).1.trans_le (h.span (.inl l)).1

theorem allowedR (h : Stage Z S q) (k : Col I) :
    Allows .right ((Z.board S).col k) (q (.inr k)) := by
  have G := soundR Z S k
  rcases h with ⟨p,h,rfl⟩|h
  · have e := G.interval (small_dial S.left.toSmall h (.inr k))
    exact ⟨e.1,e.2.le⟩
  refine ⟨?_,(h.span (.inr k)).2⟩
  exact (G.interval (small_five S.left.toSmall)).1.trans_le (h.span (.inr k)).1

end Front

namespace Scheme

def link : Tile I → Tile I → Prop
  | .inl p, .inl z => DividerSpine.Neighbor p z
  | .inl p, .inr b => p = Z.D.mount b
  | .inr _, _ => False

def zone : Tile I → Set Point := Sum.elim (Z.support S) (Front.blade Z S)
def spatial (q : Blade I → ℝ) : Tile I → Point → SaddleShell.Point :=
  Sum.elim (fun _ z => coords (S.leftChain.onto r z))
    (fun b z => coords (Front.put Z S q b z))

def root (I : SingleCut.Instance n) : Tile I := .inl none

def grade : Tile I → ℕ :=
  Sum.elim DividerTree.supportDepth (fun b => DividerTree.supportDepth (Z.D.mount b)+1)

theorem rank {i j : Tile I} (h : Z.link i j) :
    Z.grade i + 1 = Z.grade j := by
  rcases i with i|i <;> rcases j with j|j
  · obtain ⟨s,k,rfl,rfl⟩ := h
    change DividerTree.supportDepth _ + 1 = k.val+1
    unfold DividerSpine.before
    split
    · simp [DividerTree.supportDepth, *]
    · simp only [DividerTree.supportDepth]; omega
  · change i = Z.D.mount j at h
    rw [h]
    rfl
  · exact False.elim h
  · exact False.elim h

theorem link_unique {i k j : Tile I} (h : Z.link i j) (e : Z.link k j) : i = k := by
  rcases i with i|i <;> rcases k with k|k <;> rcases j with j|j <;>
    simp only [link] at h e
  · obtain ⟨s,a,rfl,rfl⟩ := h
    obtain ⟨t,b,rfl,e⟩ := e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rfl
  · rw [h,e]

theorem predecessor (j : Tile I) (h : j ≠ root I) : ∃ i, Z.link i j := by
  rcases j with (_|⟨s,a⟩)|j
  · exact (h rfl).elim
  · exact ⟨.inl (DividerSpine.before s a),s,a,rfl,rfl⟩
  · exact ⟨.inl (Z.D.mount j),rfl⟩

variable {i j k : Tile I} {x y z : Point}

theorem access {p : Support (groups I)} {b : Blade I}
    (h : Front.Stage Z S q) (hx : x ∈ Z.zone S (.inl p)) (hy : y ∈ Z.zone S (.inr b))
    (e : Z.spatial S q (.inl p) x = Z.spatial S q (.inr b) y) :
    p = Z.D.mount b := by
  rcases b with l|k
  · exact (Z.row_contact S l hx hy (Front.allowedL Z S h l) (congrArg Frame.xyz e.symm)).1
  · exact (Z.col_contact S k hx hy (Front.allowedR Z S h k) (congrArg Frame.xyz e.symm)).1

theorem connected (h : Front.Stage Z S q) (ne : i ≠ j)
    (hx : x ∈ Z.zone S i) (hy : y ∈ Z.zone S j)
    (e : Z.spatial S q i x = Z.spatial S q j y) :
    Z.link i j ∨ Z.link j i := by
  rcases i with p|b <;> rcases j with t|c
  · have he : x = y := S.leftChain.onto_injective r (congrArg Frame.xyz e)
    subst y
    exact DividerSpine.overlap (Z.rowCuts S) (Z.colCuts S) hx hy (fun a => ne (congrArg _ a))
  · exact .inl (Z.access S h hx hy e)
  · exact .inr (Z.access S h hy hx e.symm)
  · exact (Front.disjoint Z S h (show b ≠ c by simpa using ne) hx hy (congrArg Frame.xyz e)).elim

theorem triple (h : Front.Stage Z S q) (ne : i ≠ j) (ne' : i ≠ k)
    (hx : x ∈ Z.zone S i) (hy : y ∈ Z.zone S j) (hz : z ∈ Z.zone S k)
    (e : Z.spatial S q i x = Z.spatial S q j y)
    (f : Z.spatial S q i x = Z.spatial S q k z) : j = k := by
  have step {a b : Tile I} (t : Z.link a b ∨ Z.link b a) :
      Z.grade a+1 = Z.grade b ∨ Z.grade b+1 = Z.grade a := t.imp (Z.rank) (Z.rank)
  by_contra bad
  have st := step (Z.connected S h ne hx hy e)
  have su := step (Z.connected S h ne' hx hz f)
  have sv := step (Z.connected S h bad hy hz (e.symm.trans f))
  omega

theorem off_dock (q : Blade I → ℝ) (h : i ≠ root I) (hx : x ∈ Z.zone S i) :
    (S.dock.basis (Z.spatial S q i x)).1 ≤ -1 := by
  rcases i with p|b
  · exact S.dock_gap _ (Z.bridge_support S (p:=p) (fun hp => h (congrArg _ hp)) hx)
  · exact S.dock_gap _ (Z.bridge_blade S q (b:=b) hx)

theorem dock_separated {X : SaddleShell.Point}
    (foot : X ∈ (Z.base S none).foot (Z.spare S))
    (q : Blade I → ℝ) (h : i ≠ root I) (hx : x ∈ Z.zone S i) :
    1 ≤ SaddleShell.sqDist X (Z.spatial S q i x) := by
  rw [← S.dock.rigid,SaddleShell.sqDist,Z.spare_zero S foot]
  have e := Z.off_dock S q h hx
  generalize S.dock.basis (Z.spatial S q i x) = Y at *
  nlinarith [sq_nonneg ((S.dock.basis X).2.1 - Y.2.1),sq_nonneg ((S.dock.basis X).2.2 - Y.2.2)]

#print axioms connected
#print axioms triple
#print axioms dock_separated
end Scheme
end FreeNet.Distributed.Twelve
