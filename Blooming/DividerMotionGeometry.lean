import DividerMotionHinges

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion Set
open scoped Classical
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)

def polygon (d : X.layout.Face) := (X.unpack d).2.polygon

theorem name_unpack (d : X.layout.Face) : X.name (X.unpack d).1 (X.unpack d).2 = d :=
  X.names.apply_symm_apply d

theorem polygon_name (i : Panel q B) (l : (T.plate i).Face) :
    X.polygon (X.name i l) = l.polygon := by
  cases l <;> rfl

theorem polygon_base (r : Bool) (i : Panel q B) :
    X.polygon (X.layout.base r i) = ((T.plate i).base r).polygon := by
  cases r <;> rfl

theorem polygon_strip (k : Edges T) :
    X.polygon (X.layout.strip k) =
      (Plate.Face.strip (A := T.plate k.1) k.2.1 k.2.2).polygon := by
  rcases k with ⟨i,k,h⟩
  rfl

theorem contains (P : Point) (d : X.layout.Face) :
    P ∈ X.polygon d ↔ X.labels.contains P d := by
  constructor
  · intro hp
    obtain ⟨x,hx,e⟩ := ((X.unpack d).2.mem).mp hp
    exact ⟨_,_,x,X.name_unpack d,hx,e⟩
  · rintro ⟨i,l,x,e,hx,h⟩
    change X.name i l = d at e
    subst d
    rw [X.polygon_name]
    exact l.mem.mpr ⟨x,hx,h⟩

theorem all_skin : (⋃ d, X.polygon d) = T.skin := by
  ext P
  rw [mem_iUnion]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨x,_,h⟩ := ((X.unpack d).2.mem).mp hd
    exact ⟨_,x,h⟩
  · rintro ⟨i,x,h⟩
    obtain ⟨l,hl⟩ := x.label
    exact ⟨X.name i l,by rw [X.polygon_name]; exact l.mem.mpr ⟨x,hl,h⟩⟩

theorem faces (G : T.Physical) (d : X.layout.Face) :
    Convex ℝ (X.polygon d) ∧ PlanarFace (X.polygon d) ∧ HasTriangle (X.polygon d) ∧
    (vertices (X.polygon d)).Finite ∧
    X.polygon d = convexHull ℝ (vertices (X.polygon d)) :=
  (X.unpack d).2.sharp (G.sized _)

theorem genuine (G : T.Physical) (h0 : T.Safe 0)
    {d e : X.layout.Face} (hne : d ≠ e)
    (hh : (X.polygon d ∩ X.polygon e).Nonempty) :
    ¬PlanarFace (X.polygon d ∪ X.polygon e) :=
  G.genuine h0 X.name (a := (X.unpack d).2) (b := (X.unpack e).2)
    (by rw [X.name_unpack,X.name_unpack]; exact hne) hh

theorem directed (G : T.Physical) {d e : X.layout.Face} (h : X.layout.Keeps d e) :
    Cuts.Segment (X.polygon d ∩ X.polygon e) := by
  have a (r : Bool) (i j : Panel q B) (he : link m i j) :
      Cuts.Segment (X.polygon (X.layout.base r j) ∩ X.polygon (X.layout.base r i)) := by
    rw [X.polygon_base,X.polygon_base,inter_comm]
    exact G.retained r ((X.adj _ _).mpr he)
  have b (r : Bool) (k : Edges T) :
      Cuts.Segment (X.polygon (X.layout.base r k.1) ∩ X.polygon (X.layout.strip k)) := by
    rw [X.polygon_base,X.polygon_strip,Plate.strip_line]
    exact (T.plate _).line_segment (G.sized _) _ (level_in r)
  cases h with
  | first r side i hi =>
    apply a r (.inl none) (.inl (some (side,i)))
    cases side <;> simp [link,order,next,rank,supportDepth] <;> omega
  | next r side i j hij =>
    apply a r (.inl (some (side,j))) (.inl (some (side,i)))
    cases side <;> simp [link,order,next,rank,supportDepth] <;> omega
  | attach r c => exact a r (.inl (m c)) (.inr c) rfl
  | rim k =>
    rw [inter_comm]
    exact b false k
  | diagonal k => exact (Bool.false_ne_true k.property).elim
  | bridge =>
    have he := b true X.layout.bridge
    rw [show X.layout.bridge.1 = Sum.inl none from X.hub] at he
    simpa only [Layout.hub,Layout.farEnd,show X.layout.split X.layout.bridge = false from rfl,
      Bool.false_eq_true,dite_false] using he

theorem retained (G : T.Physical) (h0 : T.Safe 0)
    {d e : X.layout.Face} (h : X.layout.Adj d e) :
    Cuts.Segment (X.polygon d ∩ X.polygon e) ∧ ¬PlanarFace (X.polygon d ∪ X.polygon e) := by
  have hs : Cuts.Segment (X.polygon d ∩ X.polygon e) := by
    rcases h with h|h
    · exact X.directed G h
    · rw [inter_comm]
      exact X.directed G h
  refine ⟨hs,X.genuine G h0 (fun e => X.layout.loopless _ (e ▸ h)) ?_⟩
  obtain ⟨P,Q,_,he⟩ := hs
  rw [he]
  exact ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩

theorem exact_degree {R : Blueprint (Panel q B)} {η δ : ℝ} (g : R.Good μ η δ)
    (Y : Actual m g.tree) (d : Y.layout.Face) :
    (vertices (Y.polygon d)).ncard = Y.degree d := by
  obtain ⟨⟨i,l⟩,rfl⟩ := Y.names.surjective d
  change (vertices (Y.polygon (Y.name i l))).ncard = Y.degree (Y.name i l)
  rw [Y.polygon_name]
  exact (g.degree_eq i l).trans (by cases l <;> rfl)

#print axioms faces
#print axioms retained
#print axioms exact_degree
end FreeNet.Distributed.DividerTree.Slabs.Actual
