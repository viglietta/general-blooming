import WeldPatch

noncomputable section
namespace Welded
open SaddleShell FiniteDrawing SaddleShell.DividerMotion SaddleShell.ActualFaces
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
open Set
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {f : File} {i j k : Rows f} {p x y : Point}

def openSide (f : File) (i j : Rows f) (p : Point) : Prop :=
  ∃ x ∈ common (solid f) i j, ∃ y ∈ common (solid f) i j,
    x ≠ y ∧ ∃ t ∈ Ioo (0 : ℝ) 1, mix3 x y t = p

theorem Valid.cornerAt (h : Valid f) :
    p ∈ corners (solid f) i ↔ IsCorner (polygon (solid f) i) p := by
  change p ∈ (↑(corners (solid f) i) : Set Point) ↔ _
  rw [corner_set]
  exact ⟨(h.cells i).2.2.1 _, fun c => SparseSides.extremal_mem c⟩

theorem Valid.incidentCorner (h : Valid f) (a : p ∈ corners (solid f) i)
    (m : p ∈ polygon (solid f) j) : p ∈ corners (solid f) j := by
  by_cases n : i = j
  · exact n ▸ a
  have u := h.cornerAt.mp a
  apply h.cornerAt.mpr
  refine ⟨m, ?_⟩
  intro X hx Y hy t ht e
  have k := (h.exactJoint i j n).2.1.2.2 X hx Y hy t ht (by rw [e]; exact ⟨u.1,m⟩)
  exact u.2 X k.1.1 Y k.2.1 t ht e

theorem Valid.sharedEnds (h : Valid f) (n : i ≠ j)
    (a : x ∈ common (solid f) i j) (b : y ∈ common (solid f) i j) (v : x ≠ y) :
    common (solid f) i j = {x,y} ∧ polygon (solid f) i ∩ polygon (solid f) j = edge x y := by
  have c := h.cornerAt.mp (Finset.mem_inter.mp a).1
  have d := h.cornerAt.mp (Finset.mem_inter.mp b).1
  have s := edge_of_two (h.exactJoint i j n) v c d
    (h.cornerAt.mp (Finset.mem_inter.mp a).2).1 (h.cornerAt.mp (Finset.mem_inter.mp b).2).1
  refine ⟨?_,s⟩
  ext z
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro l
    have g := h.cornerAt.mp (Finset.mem_inter.mp l).1
    exact extreme_edge g (by rw [←s]; exact ⟨g.1,(h.cornerAt.mp (Finset.mem_inter.mp l).2).1⟩) c.1 d.1
  rintro (rfl|rfl)
  · exact a
  exact b

theorem Valid.openSeam (h : Valid f) (a : seam f i j) (m : openSide f i j p) :
    inner f i p := by
  obtain ⟨x,ax,y,ay,v,t,ht,rfl⟩ := m
  intro k hk
  by_cases n : i = k
  · exact Or.inl n.symm
  have x1 := (Finset.mem_inter.mp ax).1
  have y1 := (Finset.mem_inter.mp ay).1
  have px := (h.cornerAt.mp x1).1
  have py := (h.cornerAt.mp y1).1
  have xy := (h.exactJoint i k n).1.2.2 x px y py t ht
    ⟨mix_in (convex_convexHull ℝ _) px py ⟨ht.1.le,ht.2.le⟩,hk⟩
  have ex : x ∈ common (solid f) i k :=
    Finset.mem_inter.mpr ⟨x1,h.incidentCorner x1 xy.1.2⟩
  have ey : y ∈ common (solid f) i k :=
    Finset.mem_inter.mpr ⟨y1,h.incidentCorner y1 xy.2.2⟩
  have b : joint (solid f) i k := ⟨n,Finset.one_lt_card.mpr ⟨x,ex,y,ey,v⟩⟩
  have eq := h.closed.pairs i j k a.1 b
    ((h.sharedEnds a.1.1 ax ay v).1.trans (h.sharedEnds n ex ey v).1.symm)
  exact Or.inr (eq ▸ a)

theorem Valid.patch_not_corner (h : Valid f)
    (hi : ∀ k, p ∈ polygon (solid f) k → Relation.ReflTransGen (seam f) i k) :
    p ∉ corners (solid f) i := by
  intro hp
  let V := {j : Rows f // p ∈ corners (solid f) j}
  obtain ⟨X,Y,xy,pl⟩ := patch_planar h i
  have step : ∀ z j : V, ∃ k : V, hinge (solid f) j.val k.val ∧ z.val ≠ k.val := by
    intro z j
    obtain ⟨a,ha,b,hb,n⟩ := Finset.one_lt_card.mp
      (show 1 < (Gate.star (solid f) j.val p).card by rw [h.closed.twice _ _ j.property]; decide)
    obtain ⟨k,hk,ik⟩ : ∃ k ∈ Gate.star (solid f) j.val p, z.val ≠ k := by
      by_cases u : z.val = a
      · exact ⟨b,hb,u.symm ▸ n⟩
      exact ⟨a,ha,u⟩
    obtain ⟨jk,pk⟩ := (Finset.mem_filter.mp hk).2
    have s : seam f j.val k := by
      refine ⟨jk,X,Y,xy,?_⟩
      rintro Q (m|m)
      · exact pl Q ⟨j.val,hi _ (h.cornerAt.mp j.property).1,m⟩
      exact pl Q ⟨k,hi _ (h.cornerAt.mp pk).1,m⟩
    exact ⟨⟨k,pk⟩,(h.welded _ _ s).2.1,ik⟩
  choose next u v using step
  let start : V := ⟨i,hp⟩
  let w : ℕ → V × V := Nat.rec (motive := fun _ => V × V) (start,start)
    (fun _ st => (st.2,next st.1 st.2))
  obtain ⟨n,e⟩ := h.net.tree (fun t => (w t).2.val) (fun t => u (w t).1 (w t).2)
  exact v (w (n+1)).1 (w (n+1)).2 e

theorem Valid.corner_not_inner (h : Valid f) (hp : p ∈ corners (solid f) i) :
    ¬ inner f i p := by
  intro hi
  apply h.patch_not_corner _ hp
  intro k hk
  rcases hi k hk with rfl|m
  · exact .refl
  exact .single m

theorem Valid.inner_iff (h : Valid f) (hp : p ∈ polygon (solid f) i) :
    inner f i p ↔ single (solid f) p i ∨ ∃ j, seam f i j ∧ openSide f i j p := by
  constructor
  · intro u
    by_cases ns : single (solid f) p i
    · exact Or.inl ns
    unfold single at ns
    push Not at ns
    obtain ⟨j,hj,n⟩ := ns
    have a := (u j hj).resolve_left n
    obtain ⟨x,ax,y,ay,v⟩ := Finset.one_lt_card.mp a.1.2
    have m : p ∈ edge x y := by
      rw [←(h.sharedEnds a.1.1 ax ay v).2]
      exact ⟨hp,hj⟩
    obtain ⟨t,ht,e⟩ := m
    refine Or.inr ⟨j,a,x,ax,y,ay,v,t,⟨?_,?_⟩,e⟩
    · rcases ht.1.eq_or_lt with w|w
      · subst t
        have ex : x = p := by simpa [mix3] using e
        exact (h.corner_not_inner (i:=i) (ex ▸ (Finset.mem_inter.mp ax).1) u).elim
      exact w
    rcases ht.2.eq_or_lt with w|w
    · subst t
      have ey : y = p := by simpa [mix3] using e
      exact (h.corner_not_inner (i:=i) (ey ▸ (Finset.mem_inter.mp ay).1) u).elim
    exact w
  rintro (a|⟨j,b,c⟩)
  · exact fun k hk => Or.inl (a k hk)
  exact h.openSeam b c

#print axioms Valid.inner_iff
#print axioms Valid.patch_not_corner

end Welded
end
