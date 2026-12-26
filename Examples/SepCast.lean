import LockCert
import Sep

noncomputable section
namespace SmallLock.Table
open ContinuousBlooming.Drawings.Integer
open SaddleShell
open scoped Classical

set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def Plane.form (f : Plane) : Form := ⟨f.v.1, f.v.2.1, f.v.2.2, f.bias⟩

theorem Plane.eval (f : Plane) (p : ZVec) :
    f.form.eval (toPt p) = (f.atPt p : ℝ) := by
  simp only [form, toPt, Form.eval, atPt, dot]
  push_cast
  rfl

theorem Plane.norm_pos (f : Plane) (h : 0 < dot f.v f.v) :
    0 < f.form.a^2 + f.form.b^2 + f.form.c^2 := by
  have hp : 0 < (dot f.v f.v : ℝ) := Int.cast_pos.mpr h
  simpa only [form, dot, Int.cast_add, Int.cast_mul, pow_two] using hp

theorem plane_volume (x y z w : ZVec) :
    volume4 (toPt x) (toPt y) (toPt z) (toPt w) = ((plane x y z).atPt w : ℝ) := by
  simp only [volume4, toPt, Plane.atPt, plane, dot, cross, sub]
  push_cast
  ring

theorem dist_cast (x y : ZVec) : sqDist (toPt x) (toPt y) = (dist x y : ℝ) := by
  simp only [sqDist, toPt, dist, dot, sub, pow_two, Int.cast_sub, Int.cast_mul, Int.cast_add]

theorem tri_good {x y z : ZVec} (h : tri x y z) : Base.Good (toPt x) (toPt y) (toPt z) := by
  rw [Base.Good, dist_cast, dist_cast, dist_cast]
  unfold tri at h
  exact_mod_cast h

def supporting (v x : ZVec) : Plane := ⟨v, -dot v x⟩

theorem supporting_eval (v x y : ZVec) :
    (supporting v x).form.eval (toPt y) = (dot v (sub y x) : ℝ) := by
  rw [Plane.eval]
  congr 1
  simp only [Plane.atPt, supporting, dot, sub]
  ring

theorem inj_toPt : Function.Injective toPt := by
  intro x y eq
  simp only [toPt, Prod.mk.injEq, Int.cast_inj] at eq
  exact Prod.ext eq.1 (Prod.ext eq.2.1 eq.2.2)

variable {n : ℕ} (T : Table n)

def pts (i : Fin n) : Finset (Point × Point) :=
  ((T.row i).map (fun a => (toPt (T.P a.1), toPt (T.Q a.2)))).toFinset

theorem pts_iff (i : Fin n) (x : Point × Point) :
    x ∈ T.pts i ↔ ∃ a ∈ T.row i, (toPt (T.p a), toPt (T.q a)) = x := by
  rw [pts, List.mem_toFinset, List.mem_map]
  rfl

theorem points_iff (b : Bool) (i : Fin n) (x : Point) :
    x ∈ Gate.points T.pts b i ↔ ∃ a ∈ T.row i, toPt (T.pos b a) = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (T.pts_iff i y).mp hy
    exact ⟨a, ha, by cases b <;> rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (T.pts_iff i _).mpr ⟨a, ha, rfl⟩, by cases b <;> rfl⟩

theorem triple_mem (i : Fin n) (h : 3 ≤ (T.row i).length) :
    toPt (T.first i) ∈ Gate.points T.pts false i ∧
    toPt (T.second i) ∈ Gate.points T.pts false i ∧
    toPt (T.third i) ∈ Gate.points T.pts false i := by
  have mem (k : ℕ) (hk : k < (T.row i).length) :
      toPt (T.p ((T.row i).getD k default)) ∈ Gate.points T.pts false i := by
    apply (T.points_iff false i _).mpr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact ⟨(T.row i)[k], List.getElem_mem hk, rfl⟩
  exact ⟨mem 0 (by omega), mem 1 (by omega), mem 2 h⟩

theorem match_pos (b : Bool) {x y : IX}
    (h : if b then y.2 = x.2 else y.1 = x.1) : toPt (T.pos b y) = toPt (T.pos b x) := by
  cases b
  · change y.1 = x.1 at h
    exact congrArg (fun a => toPt (T.P a)) h
  · change y.2 = x.2 at h
    exact congrArg (fun a => toPt (T.Q a)) h

end SmallLock.Table
end
