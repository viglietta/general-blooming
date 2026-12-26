import SolverShellShiftSpots

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open DividerSpine
open DividerTree (Support)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I) (S : Scale I r D)
    (i : Fin (groups I))

theorem parent_left_index
    (v : (Z.baseSheet S (before false i)).outline.Vertex)
    (e : v.val = (Z.rowCuts S).beginPoint false i) :
    (Z.baseSheet S (before false i)).outline.ordinal (Z.supportHead S (before false i)) v =
      Z.leftSpot S i.val ((Z.rowCuts S).seamIndex i.val) := by
  have g := Z.leftSpot_eq S (p:=before false i) (j:=(Z.rowCuts S).seamIndex i.val) v
    (other_before (by decide : true ≠ false) i)
  rw [index_before] at g
  exact g (e.symm ▸ (Z.rowCuts S).block_entry i)

theorem parent_right_index
    (v : (Z.baseSheet S (before true i)).outline.Vertex)
    (e : v.val = (Z.colCuts S).endPoint true i) :
    (Z.baseSheet S (before true i)).outline.ordinal (Z.supportHead S (before true i)) v =
      Z.rightSpot S i.val ((Z.colCuts S).seamIndex i.val) := by
  have g := Z.rightSpot_eq S (p:=before true i) (j:=(Z.colCuts S).seamIndex i.val) v
    (other_before (by decide : false ≠ true) i)
  rw [index_before] at g
  exact g (e.symm ▸ (Z.colCuts S).block_exit i)

theorem child_left_index
    (v : (Z.baseSheet S (some (false,i))).outline.Vertex)
    (e : v.val = (Z.rowCuts S).endPoint false i) :
    (Z.baseSheet S (some (false,i))).outline.ordinal (Z.supportHead S (some (false,i))) v =
      (Z.supportRun S (some (false,i))).steps+1 := by
  apply (Z.supportLoop S (some (false,i))).locate (Z.supportHead_eq S (some (false,i)))
  refine ⟨le_rfl,?_⟩
  rw [e]
  let L := S.leftChain.runTo false (Z.rowMark i+1) ((Z.rowCuts S).stopAt (i.val+1))
  let p := S.leftChain.outlet false (Z.rowMark i)
  change (L.join (Trail.single p)).pt (L.join (Trail.single p)).steps = p
  simp only [Trail.join,Trail.single,Nat.add_zero,ite_eq_right (by omega : ¬ L.steps+1 ≤ L.steps)]

theorem child_right_index
    (v : (Z.baseSheet S (some (true,i))).outline.Vertex)
    (e : v.val = (Z.colCuts S).beginPoint true i) :
    (Z.baseSheet S (some (true,i))).outline.ordinal (Z.supportHead S (some (true,i))) v = 0 := by
  have g : v = Z.supportHead S (some (true,i)) := by
    rw [Z.supportHead_eq]
    exact Subtype.ext e
  rw [g,SaddlePolygon.Boundary.Outline.ordinal_base]

def railOffset {q : ℕ} {C : Chain} (A : Cuts C q) (k t : ℕ) :=
  2*((t-1)-A.startAt k)

theorem mount_left_index (l : Row I)
    (v : (Z.baseSheet S (Z.D.mount (.inl l))).outline.Vertex)
    (e : v.val = Z.rowPoint S l (1/2)) :
    let p := Z.D.mount (.inl l)
    let k := DividerSpine.index false p
    (Z.baseSheet S p).outline.ordinal (Z.supportHead S p) v =
      Z.leftSpot S k (railOffset (Z.rowCuts S) k (Z.rowNum l)) := by
  intro p k
  have hi : Z.rowNum l - 1 ≤ S.leftChain.n := Nat.sub_le_sub_right (place_le Z.rowKey l) 1
  have t := (Z.rowCuts S).between (index_bound false p) hi (Z.row_after l)
  apply Z.leftSpot_eq S (p:=p)
  · unfold p
    rcases Z.D.left_chain l with h|⟨a,h⟩ <;> rw [h] <;> rfl
  rw [e]
  simp only [rowPoint,Chain.joint_lo]
  exact S.leftChain.near_address false t.1 t.2

theorem mount_right_index (l : Col I)
    (v : (Z.baseSheet S (Z.D.mount (.inr l))).outline.Vertex)
    (e : v.val = Z.colPoint S l (-(1/2))) :
    let p := Z.D.mount (.inr l)
    let k := DividerSpine.index true p
    (Z.baseSheet S p).outline.ordinal (Z.supportHead S p) v =
      Z.rightSpot S k (railOffset (Z.colCuts S) k (Z.colNum l)) := by
  intro p k
  have hi : Z.colNum l - 1 ≤ S.rightChain.n := Nat.sub_le_sub_right (place_le Z.colKey l) 1
  have t := (Z.colCuts S).between (index_bound true p) hi (Z.col_after l)
  apply Z.rightSpot_eq S (p:=p)
  · unfold p
    rcases Z.D.right_chain l with h|⟨a,h⟩ <;> rw [h] <;> rfl
  rw [e]
  simp only [colPoint,Chain.joint_hi]
  exact S.rightChain.far_address true t.1 t.2

#print axioms parent_left_index
#print axioms child_right_index
#print axioms mount_left_index
#print axioms mount_right_index
end FreeNet.Distributed.Twelve.Scheme
