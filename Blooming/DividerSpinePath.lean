import DividerSpineCarry

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion Build
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n}
namespace Scheme
variable (Z : Scheme I)

theorem child_ne {i j : Tile I} (h : Z.link i j) : j ≠ root I := by
  intro e
  subst j
  have z := Z.rank h
  change Z.grade i + 1 = 0 at z
  omega

def up (j : Tile I) :=
  if h : j = root I then root I else (Z.predecessor j h).choose

theorem up_eq {i j : Tile I} (e : Z.link i j) : Z.up j = i := by
  rw [up,dite_eq_right (Z.child_ne e)]
  exact Z.link_unique (Z.predecessor j (Z.child_ne e)).choose_spec e

theorem up_lt (j : Tile I) (h : j ≠ root I) : Z.grade (Z.up j) < Z.grade j := by
  rw [up,dite_eq_right h]
  exact (Z.rank (Z.predecessor j h).choose_spec).le

variable {α : Type} (z : α) (f : Tile I → α → α)

def walk (Z : Scheme I) (z : α) (f : Tile I → α → α) (j : Tile I) : α :=
  if h : j = root I then z else f j (Z.walk z f (Z.up j))
termination_by Z.grade j
decreasing_by exact Z.up_lt j h

theorem walk_root : Z.walk z f (root I) = z := by
  rw [walk,dite_eq_left rfl]

theorem walk_edge {i j : Tile I} (h : Z.link i j) :
    Z.walk z f j = f j (Z.walk z f i) := by
  rw [walk,dite_eq_right (Z.child_ne h),Z.up_eq h]

variable (J : Tile I → Joint)

def transport : Tile I → Motion :=
  Z.walk Motion.blank (fun j M => M.comp (Motion.pose (J j) 0))

def ready (j : Tile I) := (Z.transport J (Z.up j)).adjust (J j)

def list : Tile I → List Joint :=
  Z.walk [] (fun j L => Z.ready J j :: L)

theorem transport_edge {i j : Tile I} (h : Z.link i j) :
    Z.transport J j = (Z.transport J i).comp (Motion.pose (J j) 0) :=
  Z.walk_edge _ _ h

theorem ready_edge {i j : Tile I} (h : Z.link i j) :
    Z.ready J j = (Z.transport J i).adjust (J j) := by
  rw [ready,Z.up_eq h]

theorem list_edge {i j : Tile I} (h : Z.link i j) :
    Z.list J j = Z.ready J j :: Z.list J i := Z.walk_edge _ _ h

def moving (u : ℝ) (i : Tile I) (X : Point) :=
  DividerMotion.run 0 false u (Z.list J i) ((Z.transport J i).f X)

theorem moving_root (u : ℝ) (X : Point) :
    Z.moving J u (root I) X = X := by
  rw [moving,list,transport,Z.walk_root,Z.walk_root]
  rfl

theorem moving_edge {i j : Tile I} (h : Z.link i j) (u : ℝ) (X : Point) :
    Z.moving J u j X = Z.moving J u i ((Motion.pose (J j) u).f X) := by
  rw [moving,moving,Z.list_edge J h,Z.ready_edge J h,Z.transport_edge J h,DividerMotion.run]
  exact congrArg (DividerMotion.run 0 false u (Z.list J i)) ((Z.transport J i).adjust_rotate _ _ _)

#print axioms moving_edge
end Scheme
end FreeNet.Distributed.Twelve
