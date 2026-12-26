import StripNominal

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

theorem count_three (W : View) : 3 ≤ W.size := by
  rw [View.size,W.P.size W.i]
  let P := W.P
  let i := W.i
  have a : i.val ≠ (P.next i).val := fun e => (P.edge_next i).diff (Subtype.ext e)
  have b : (P.prev i).val ≠ i.val := fun e => (P.edge_prev i).diff (Subtype.ext e)
  have c : (P.prev i).val ≠ (P.next i).val := fun e => P.distinct i (Subtype.ext e)
  have sub : {(P.prev i).val,i.val,(P.next i).val} ⊆ P.verts := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (P.prev i).property
    · exact i.property
    · exact (P.next i).property
  exact le_trans (by simp [Finset.card_insert_of_notMem,a,b,c]) (Finset.card_le_card sub)

theorem at_val (W : View) (j : W.P.Index W.i) :
    W.atNum j.val = (W.P.labels W.i j).val := by
  rw [View.atNum,View.select,dite_eq_left (show j.val < W.size from j.isLt)]

theorem directed (W : View) (v : W.P.Vertex) :
    let k := W.P.ordinal W.i v
    k < W.size ∧ W.atNum k = v.val ∧ W.atNum ((k+1)%W.size) = (W.P.next v).val := by
  let j := (W.P.labels W.i).symm v
  have e : W.P.labels W.i j = v := Equiv.apply_symm_apply _ _
  refine ⟨j.isLt,(at_val W j).trans (congrArg Subtype.val e),?_⟩
  have u := at_val W (j+1)
  rw [W.P.labels_next,e,Fin.val_add,
    show (1 : W.P.Index W.i).val = 1 % (W.P.n W.i+1) by rfl,Nat.add_mod_mod] at u
  exact u

variable {m : ℕ} {J : SingleCut.Instance m} {r D : ℝ}
  (Z : Scheme J) (S : Scale J r D) (q : Blade J → ℝ)

def rim (i : Tile J) (k : ℕ) : R × R :=
  let W := tileView Z S q i
  (Z.spatial S q i (W.atNum k),Z.spatial S q i (W.atNum ((k+1)%W.size)))

theorem rim_ordinal (i : Tile J) (v : (Z.sheet S q i).outline.Vertex) :
    let k := (Z.sheet S q i).outline.ordinal (Z.rawHead S q i) v
    k < (tileView Z S q i).size ∧
    rim Z S q i k = (Z.spatial S q i v.val,Z.spatial S q i ((Z.sheet S q i).outline.next v).val) := by
  have e := directed (tileView Z S q i) v
  exact ⟨e.1,Prod.ext (congrArg (Z.spatial S q i) e.2.1) (congrArg (Z.spatial S q i) e.2.2)⟩

theorem rim_zero (i : Tile J) :
    rim Z S q i 0 = (Z.spatial S q i (Z.rawHead S q i).val,
      Z.spatial S q i ((Z.sheet S q i).outline.next (Z.rawHead S q i)).val) := by
  have e := (rim_ordinal Z S q i (Z.rawHead S q i)).2
  rw [SaddlePolygon.Boundary.Outline.ordinal_base] at e
  exact e

theorem rim_support (i : DividerTree.Support (groups J)) (x y : SaddlePolygon.Point)
    (h : DividerSpine.Consecutive (Z.baseSheet S i).outline x y) :
    let k := (Z.baseSheet S i).outline.ordinal (Z.supportHead S i) h.choose
    k < (tileView Z S q (.inl i)).size ∧
    rim Z S q (.inl i) k = (SaddleKin.coords (S.leftChain.onto r x),
      SaddleKin.coords (S.leftChain.onto r y)) := by
  have g := rim_ordinal Z S q (.inl i) h.choose
  exact ⟨g.1,g.2.trans (Prod.ext (congrArg (Z.spatial S q (.inl i)) h.choose_spec.1)
    (congrArg (Z.spatial S q (.inl i)) h.choose_spec.2))⟩

theorem rim_row (i : Row J) :
    rim Z S q (.inr (.inl i)) 0 =
    (SaddleKin.coords (S.leftChain.onto r (Z.rowPoint S i (1/2))),
      SaddleKin.coords (S.leftChain.onto r (Z.rowPoint S i (-(1/2))))) := by
  let E := (Z.board S).bladeL i
  have h (t : ℝ) := congrArg SaddleKin.coords (Z.row_lift S i (q (.inl i)) t)
  exact (rim_zero Z S q _).trans (Prod.ext
    ((congrArg (Z.spatial S q (.inr (.inl i))) E.left).trans (h _))
    ((congrArg (Z.spatial S q (.inr (.inl i))) E.right).trans (h _)))

theorem rim_col (i : Col J) :
    rim Z S q (.inr (.inr i)) 0 =
    (SaddleKin.coords (S.leftChain.onto r (Z.colPoint S i (1/2))),
      SaddleKin.coords (S.leftChain.onto r (Z.colPoint S i (-(1/2))))) := by
  let E := (Z.board S).bladeR i
  have h (t : ℝ) := congrArg SaddleKin.coords (Z.col_lift S i (q (.inr i)) t)
  exact (rim_zero Z S q _).trans (Prod.ext
    ((congrArg (Z.spatial S q (.inr (.inr i))) E.left).trans (h _))
    ((congrArg (Z.spatial S q (.inr (.inr i))) E.right).trans (h _)))

def same {α : Type} (u v : α × α) : Prop := u = v ∨ u = v.swap

theorem contacts (j : Tile J) (h : j ≠ Scheme.root J) :
    let i := Serial.above Z j
    let p := Paired.codes Z S j
    Z.link i j ∧ p.1 < (tileView Z S q i).size ∧ p.2 < (tileView Z S q j).size ∧
    same (rim Z S q i p.1) (rim Z S q j p.2) := by
  intro i p
  dsimp only [i,p]
  rcases j with (_|⟨b,k⟩)|l|k
  · exact False.elim (h rfl)
  · have t := Paired.cut_location Z S b k
    have w := rim_support Z S q _ _ _ t.1
    have v := rim_support Z S q _ _ _ t.2
    rw [Paired.cut_codes]
    exact ⟨⟨b,k,rfl,rfl⟩,w.1,v.1,.inr (w.2.trans (congrArg Prod.swap v.2.symm))⟩
  · have w := rim_support Z S q _ _ _ (Paired.mountL_location Z S l)
    rw [Paired.mountL_codes]
    exact ⟨rfl,w.1,Nat.succ_pos _,.inl (w.2.trans (rim_row Z S q l).symm)⟩
  · have w := rim_support Z S q _ _ _ (Paired.mountR_location Z S k)
    rw [Paired.mountR_codes]
    exact ⟨rfl,w.1,Nat.succ_pos _,.inr (w.2.trans (congrArg Prod.swap (rim_col Z S q k).symm))⟩

variable (J)
def edge (i : Tile J) (k : ℕ) := (label J i k,label J i ((k+1)%sideCount J i))

theorem sizes (i : Tile J) : 3 ≤ sideCount J i ∧ sideCount J i ≤ 12 := by
  refine ⟨count_three _,?_⟩
  have a := (build J).twelve_sides (explicit_scale J) (initial J) i
  rw [DividerSpine.Sheet.count] at a
  rw [sideCount,View.size, SaddlePolygon.Boundary.Outline.size]
  exact a

def liftEdge (e : Vec × Vec) := (lift e.1,lift e.2)

theorem edge_lift (i : Tile J) (k : ℕ) :
    liftEdge (edge J i k) = rim (build J) (explicit_scale J) (initial J) i k := by
  exact Prod.ext (label_spec J i k) (label_spec J i _)

theorem liftEdge_inj : Function.Injective liftEdge := by
  rintro ⟨⟨x,y,z⟩,⟨a,b,c⟩⟩ ⟨⟨x',y',z'⟩,⟨a',b',c'⟩⟩ h
  simpa only [liftEdge,lift,Prod.mk.injEq,Rat.cast_inj] using h

theorem incidence (j : Tile J) (h : j ≠ Scheme.root J) :
    (build J).link (parent J j) j ∧
    (sides J j).1 < sideCount J (parent J j) ∧ (sides J j).2 < sideCount J j ∧
    same (edge J (parent J j) (sides J j).1) (edge J j (sides J j).2) := by
  obtain ⟨a,b,c,e⟩ := contacts (build J) (explicit_scale J) (initial J) j h
  refine ⟨a,b,c,?_⟩
  rcases e with e|e
  · left
    apply liftEdge_inj
    rw [edge_lift,edge_lift]
    exact e
  · right
    apply liftEdge_inj
    rw [edge_lift, show ∀ u, liftEdge (Prod.swap u) = (liftEdge u).swap from fun _ => rfl,edge_lift]
    exact e

#print axioms sizes
#print axioms incidence
end PairedInteger.Strip
end
