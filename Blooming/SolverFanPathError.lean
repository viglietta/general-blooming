import SolverFanShadow

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords point)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Book.Attach (compose)
open Error (Close)
set_option maxHeartbeats 300000

variable {x y w : Point} {r s : ℝ}

theorem Error.Close.step (a : Close (x-y) r) (b : Close (y-w) s) :
    Close (x-w) (r+s) := by
  have c := a.add b
  rwa [sub_add_sub_cancel] at c

theorem Error.Close.pushed (a : Close (x-y) r) (P : Placement) :
    Close (P.f x - P.f y) r := by
  refine ⟨a.nonneg,?_⟩
  rw [Error.norm2,Book.Spine.square,P.rigid,← Book.Spine.square]
  exact a.bound

theorem Error.Close.reverse (a : Close (x-y) r) : Close (y-x) r := by
  simpa only [neg_sub] using a.neg

theorem Error.Close.same (x : Point) : Close (x-x) 0 := by
  refine ⟨le_rfl,?_⟩
  rw [sub_self,Error.norm_coords]
  simp

theorem orbit_step {q o : V} {r B : ℝ} {d : V} {z : Spin}
    (v : FreeNet.Spin.valid d z) (p : Close (coords q) r)
    (b : Close (coords o) B) : Close (coords (turnAt d z o q)) (r+B+B) := by
  have u : turnAt d z o o = o := by
    ext <;> simp [turnAt,SaddleKin.add,SaddleKin.sm,SaddleKin.sub,
      SaddleKin.cross,SaddleKin.transform]
  have c : Close (coords (turnAt d z o q) - coords (turnAt d z o o)) (r+B) :=
    (p.sub b).pushed (rotation d o z v)
  rw [u] at c
  simpa only [sub_add_cancel] using c.add b

variable {J : Type} (d o : J → V) (z : J → Spin) (v : ∀ i, FreeNet.Spin.valid (d i) (z i))
    {P Q : Placement} {A C : J → Placement} {l : List J} {q : V} {R B W ε : ℝ}

include v in
theorem orbit_radius (orig : ∀ i, Close (coords (o i)) B)
    (l : List J) (p : Close (coords q) R) :
    Close (coords (orbit d o z l q)) (R+2*(l.length:ℝ)*B) := by
  induction l with
  | nil => simpa [orbit] using p
  | cons i l ih =>
    exact (orbit_step (v i) ih (orig i)).widen (by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]; exact le_of_eq (by ring))

theorem path_error (k : Itinerary A C P l Q)
    (orig : ∀ i, Close (coords (o i)) B)
    (gap : ∀ i p, Close (coords p - coords (o i)) W →
      Close ((C i).f (coords p) -
        (shadow (A i) (d i) (o i) (z i) (v i)).f (coords p)) ε)
    (p : Close (coords q) R) (wide : R+(2*(l.length:ℝ)+1)*B ≤ W) :
    Close (Q.f (coords q) - (chain P d o z v l).f (coords q)) ((l.length:ℝ)*ε) := by
  induction k with
  | done => simpa [chain] using Error.Close.same (P.f (coords q))
  | @next i l Q _ ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at wide
    have b := (orig i).nonneg
    have y := ih (by linarith only [wide,b])
    rw [chain_eq] at y
    have t := (orbit_radius d o z v orig l p).sub (orig i)
    have u := gap i _ (t.widen (by linarith only [wide,b]))
    rw [chain_eq,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact y.step u

theorem moved_corner (k : Itinerary A C P l Q)
    (orig : ∀ i, Close (coords (o i)) B)
    (gap : ∀ i p, Close (coords p - coords (o i)) W →
      Close ((C i).f (coords p) -
        (shadow (A i) (d i) (o i) (z i) (v i)).f (coords p)) ε)
    (p : Close (coords q) R) (wide : R+(2*(l.length:ℝ)+1)*B ≤ W)
    (u : Close (x - coords q) r) :
    Close (Q.f x - (chain P d o z v l).f (coords q)) (r+(l.length:ℝ)*ε) :=
  (u.pushed Q).step (path_error d o z v k orig gap p wide)

#print axioms moved_corner
end TriangleTree.Blade.Joint
