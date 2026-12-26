import SolverFanPlanPin

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Error (Close allowance slope)
set_option maxHeartbeats 340000

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {e f : Entry a} {d o : V} {z : Spin} {W cost : ℝ}

variable {J : Type}
namespace Plan
variable (P : Plan a b J W cost) {root leaf : Entry a}
    {l m : List J} {i : J} {p : Point}

theorem keeps_step (l : List J) (u : ∃ t, p = line (P.d i) (P.o i) t) :
    P.Keeps l (l ++ [i]) p := by
  refine ⟨[i],rfl,?_⟩
  simp only [List.mem_singleton,forall_eq]
  exact u

theorem keeps_trans {k : List J} (a : P.Keeps l m p) (b : P.Keeps m k p) :
    P.Keeps l k p := by
  obtain ⟨v,rfl,h⟩ := a
  obtain ⟨w,rfl,g⟩ := b
  refine ⟨v++w,List.append_assoc _ _ _,fun j hj => ?_⟩
  exact (List.mem_append.mp hj).elim (h j) (g j)

theorem initial_step (root : Entry a) (l : List J) (i : J) (q : V) :
    (P.initial root (l++[i])).f (coords q) =
    (P.initial root l).f (coords (turnAt (P.d i) (P.z i) (P.o i) q)) := by
  unfold initial chain
  rw [List.foldl_append]
  rfl

theorem still (root : Entry a) (l : List J) (u : P.z i = (0,0)) :
    P.initial root (l++[i]) = P.initial root l := by
  refine placement_eq fun p => ?_
  have w := P.initial_step root l i (SaddleKin.point p)
  have e (q : V) : turnAt (P.d i) (0,0) (P.o i) q = q := by
    ext <;> simp only [turnAt,SaddleKin.transform,SaddleKin.add,SaddleKin.sub,SaddleKin.sm] <;> ring
  rw [u,e] at w
  exact w

theorem joint (root : Entry a) (l : List J) (i : J)
    (a : P.d i = d) (b : P.o i = o) (c : P.z i = z) :
    P.Joins root l (l ++ [i]) d o z := by
  subst d o z
  exact ⟨⟨0,1,zero_ne_one,P.keeps_step l ⟨0,rfl⟩,P.keeps_step l ⟨1,rfl⟩⟩,
    P.initial_step root l i⟩

theorem joint_block (root : Entry a) (l m : List J) (i : J)
    (a : P.d i = d) (b : P.o i = o) (c : P.z i = z)
    (flat : ∀ j ∈ m, P.d j = d ∧ P.o j = o ∧ P.z j = (0,0)) :
    P.Joins root l ((l ++ m) ++ [i]) d o z := by
  have aux : P.initial root (l ++ m) = P.initial root l := by
    induction m generalizing l with
    | nil => rw [List.append_nil]
    | cons j m ih =>
      rw [show l ++ j::m = (l++[j])++m by simp]
      exact (ih _ (fun k hk => flat k (List.mem_cons_of_mem _ hk))).trans
        (P.still root l (flat j (by simp)).2.2)
  have steps (t : ℝ) : P.Keeps l (l ++ m) (line d o t) := by
    refine ⟨m,rfl,fun j hj => ⟨t,?_⟩⟩
    rw [(flat j hj).1,(flat j hj).2.1]
  have H := P.joint root (l++m) i a b c
  obtain ⟨t,u,h,k,r⟩ := H.along
  refine ⟨⟨t,u,h,P.keeps_trans (steps t) k,P.keeps_trans (steps u) r⟩,fun q => ?_⟩
  rw [H.origin,aux]

#print axioms joint_block
end Plan
end TriangleTree.Blade.Joint
