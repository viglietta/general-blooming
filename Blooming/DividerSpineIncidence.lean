import DividerSpinePartition

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open DividerTree (Support)
variable {q : ℕ} {C D : Chain} {u v : ℝ} {p z : Support q}

theorem index_ext (a : index false p = index false z) (b : index true p = index true z) :
    p = z := by
  rcases p with _|⟨_|_,i⟩ <;> rcases z with _|⟨_|_,j⟩ <;> simp [index] at *
  all_goals first | exact Fin.ext a | exact Fin.ext b

theorem index_bound (s : Bool) (p : Support q) : index s p ≤ q := by
  rcases p with _|⟨t,i⟩
  · exact Nat.zero_le _
  · cases s <;> cases t <;> simp [index]

theorem increment {C : Chain} (A : Cuts C q) (h : C.side u v)
    {s : Bool} (a : A.layer (index s p) u v) (b : A.layer (index s z) u v)
    (he : index s p < index s z) : ∃ i : Fin q,
    index s p = i.val ∧ index s z = i.val+1 ∧ A.gap i u v = 0 :=
  A.two_layers h a b he (index_bound _ _)

variable (A : Cuts C q) (B : Cuts D q)

theorem panel_left (h : Panel A B p u v) (e : 0 < index false p) :
    1 < u ∧ v < 1/100 := by
  rcases p with _|⟨_|_,i⟩
  · contradiction
  · exact A.home (i:=i) h.1.1 h.2.1
  · contradiction

theorem panel_right (h : Panel A B p u v) (e : 0 < index true p) :
    1 < v ∧ u < 1/100 := by
  rcases p with _|⟨_|_,i⟩
  · contradiction
  · contradiction
  · exact B.home (i:=i) h.1.2.1 h.2.2

theorem left_zero (h : Panel A B p u v) (e : u ≤ 1) : index false p = 0 :=
  Nat.eq_zero_of_not_pos (fun x => e.not_gt (panel_left A B h x).1)

theorem right_zero (h : Panel A B p u v) (e : v ≤ 1) : index true p = 0 :=
  Nat.eq_zero_of_not_pos (fun x => e.not_gt (panel_right A B h x).1)

def Neighbor (p z : Support q) := ∃ (s : Bool) (i : Fin q),
  p = before s i ∧ z = some (s,i)

theorem left_neighbor (a : Panel A B p u v) (b : Panel A B z u v)
    (e : index false p < index false z) : Neighbor p z := by
  obtain ⟨i,hi,hj,_⟩ := increment A a.1.1 a.2.1 b.2.1 e
  have l : v ≤ 1 := by linarith [(panel_left A B b (by omega)).2]
  exact ⟨false,i,index_ext (hi.trans (index_before _ _).symm)
    ((right_zero A B a l).trans (other_before (by decide : true ≠ false) i).symm),
    index_ext hj (right_zero A B b l)⟩

theorem right_neighbor (a : Panel A B p u v) (b : Panel A B z u v)
    (e : index true p < index true z) : Neighbor p z := by
  obtain ⟨i,hi,hj,_⟩ := increment B a.1.2.1 a.2.2 b.2.2 e
  have l : u ≤ 1 := by linarith [(panel_right A B b (by omega)).2]
  exact ⟨true,i,index_ext
    ((left_zero A B a l).trans (other_before (by decide : false ≠ true) i).symm)
    (hi.trans (index_before _ _).symm),index_ext (left_zero A B b l) hj⟩

theorem overlap (a : Panel A B p u v) (b : Panel A B z u v) (ne : p ≠ z) :
    Neighbor p z ∨ Neighbor z p := by
  rcases lt_trichotomy (index false p) (index false z) with h|h|h
  · exact .inl (left_neighbor A B a b h)
  · rcases lt_trichotomy (index true p) (index true z) with g|g|g
    · exact .inl (right_neighbor A B a b g)
    · exact (ne (index_ext h g)).elim
    · exact .inr (right_neighbor A B b a g)
  · exact .inr (left_neighbor A B b a h)

theorem no_triple {w : Support q} (a : Panel A B p u v) (b : Panel A B z u v)
    (c : Panel A B w u v) (ne : p ≠ z) (ne' : p ≠ w) : z = w := by
  let f := fun x : Support q => index false x + index true x
  have near (x y) (n : Neighbor x y) : f x + 1 = f y := by
    obtain ⟨s,i,rfl,rfl⟩ := n
    unfold f
    cases s
    · rw [index_before,other_before (by decide : true ≠ false)]
      simp [index]
    · rw [index_before,other_before (by decide : false ≠ true)]
      simp [index]
  have step (x y) (hx : Panel A B x u v) (hy : Panel A B y u v) (e : x ≠ y) :
      f x+1 = f y ∨ f y+1 = f x :=
    (overlap A B hx hy e).imp (near _ _) (near _ _)
  by_contra g
  have a' := step _ _ a b ne
  have b' := step _ _ a c ne'
  have c' := step _ _ b c g
  omega

theorem hub_bridge (h : Panel A B p u v) (he : u+v = 17/10) : p = none := by
  have hu := le_of_not_gt (fun e => (C.sum_above e h.1.1).ne he)
  have hv := le_of_not_gt (fun e => (D.sum_above e h.1.2.1).ne (by linarith : v+u=17/10))
  exact index_ext (left_zero A B h (by linarith)) (right_zero A B h (by linarith))

theorem hub_long (eq : C.w = D.w) (h : Panel A B p u v) (he : C.long D u v = 0) :
    p = none := by
  have hu := ((C.long_exact D eq he).mp h.1).2
  have hv := ((D.long_exact C eq.symm ((C.long_symm D eq u v).symm.trans he)).mp
    ((C.flip D eq).mp h.1)).2
  exact index_ext (left_zero A B h (hu.trans C.start_box.2.le))
    (right_zero A B h (hv.trans D.start_box.2.le))

theorem compare_index {p z : Support q} {s : Bool}
    (h : ∀ j : Fin q, j.val < index s p ↔ j.val < index s z) :
    index s p = index s z := by
  have a := index_bound s p
  have b := index_bound s z
  rcases lt_trichotomy (index s p) (index s z) with l|l|l
  · exact (lt_irrefl _ ((h ⟨index s p,by omega⟩).mpr l)).elim
  · exact l
  · exact (lt_irrefl _ ((h ⟨index s z,by omega⟩).mp l)).elim

theorem attach_near {k : ℕ} (hk : k ≤ C.n) (h : C.Attached k (-C.T*v) u) :
    v ≤ 1 := by
  have a := (sub_le_sub_right (center_strict.monotone (Nat.zero_le k)) (C.w/2)).trans h.1.1
  change C.lo 0 ≤ u at a
  have l := C.wing_end (C.rail_wing hk h)
  have e := C.rail_box hk (by linarith [C.start_box] : -2 ≤ u) (by linarith [C.last_bounds])
  have := C.narrow_side (h.2.symm ▸ e.1)
  linarith

theorem left_owner {k : ℕ} (hk : k ≤ C.n) (h : C.Attached k (-C.T*v) u)
    (g : ∀ i : Fin q, i.val < index false p ↔ A.mark i < k) (e : index true p = 0) :
    Panel A B z u v ↔ z = p := by
  have a := ((C.attach_frame D hk).mpr h).1
  have l := attach_near hk h
  constructor
  · intro b
    exact index_ext (compare_index fun j =>
      (((A.attached_layer hk h).mp b.2.1) j).trans (g j).symm)
      ((right_zero A B b l).trans e.symm)
  · rintro rfl
    exact ⟨a,(A.attached_layer hk h).mpr g,by rw [e]; exact B.near_zero a.2.1 l⟩

theorem right_owner (eq : C.w = D.w) {k : ℕ} (hk : k ≤ D.n) (h : D.Attached k (-D.T*u) v)
    (g : ∀ i : Fin q, i.val < index true p ↔ B.mark i < k) (e : index false p = 0) :
    Panel A B z u v ↔ z = p := by
  have a := (C.flip D eq).mpr (((D.attach_frame C hk).mpr h).1)
  have l := attach_near hk h
  constructor
  · intro b
    exact index_ext ((left_zero A B b l).trans e.symm)
      (compare_index fun j => (((B.attached_layer hk h).mp b.2.2) j).trans (g j).symm)
  · rintro rfl
    exact ⟨a,by rw [e]; exact A.near_zero a.1 l,(B.attached_layer hk h).mpr g⟩

#print axioms left_owner
#print axioms right_owner
#print axioms overlap
#print axioms no_triple
#print axioms hub_bridge
end FreeNet.Distributed.DividerSpine
