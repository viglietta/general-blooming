import LockCert
import Sep
import SepCast

noncomputable section
namespace SmallLock.Table
open ContinuousBlooming.Drawings.Integer
open SaddleShell
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {n : ℕ} (T : Table n)

theorem sep_real (b : Bool) (i j : Fin n) {h : Hint} (s : T.Sep b i j h) :
    ∃ f : Form,
    (∀ x ∈ Gate.points T.pts b i, 0 ≤ f.eval x ∧ (f.eval x = 0 → x ∈ Gate.points T.pts b j)) ∧
    (∀ y ∈ Gate.points T.pts b j, f.eval y ≤ 0 ∧ (f.eval y = 0 → y ∈ Gate.points T.pts b i)) ∧
    (b = false → ∃ x ∈ Gate.points T.pts b i, 0 < f.eval x) := by
  refine ⟨(T.half b h).form, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (T.points_iff b i x).mp hx
    rw [Plane.eval]
    rcases s.1 a ha with pos | ⟨zero, y, hy, eq⟩
    · have r : 0 < ((T.half b h).atPt (T.pos b a) : ℝ) := Int.cast_pos.mpr pos
      exact ⟨r.le, fun z => False.elim (r.ne' z)⟩
    · rw [zero, Int.cast_zero]
      exact ⟨le_rfl, fun _ => (T.points_iff b j _).mpr ⟨y, hy, T.match_pos b eq⟩⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (T.points_iff b j x).mp hx
    rw [Plane.eval]
    rcases s.2.1 a ha with neg | ⟨zero, y, hy, eq⟩
    · have r : ((T.half b h).atPt (T.pos b a) : ℝ) < 0 := Int.cast_lt_zero.mpr neg
      exact ⟨r.le, fun z => False.elim (r.ne z)⟩
    · rw [zero, Int.cast_zero]
      exact ⟨le_rfl, fun _ => (T.points_iff b i _).mpr ⟨y, hy, T.match_pos b eq⟩⟩
  · intro e
    obtain ⟨a, ha, pos⟩ := s.2.2 e
    refine ⟨_, (T.points_iff b i _).mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [Plane.eval]
    exact Int.cast_pos.mpr pos

theorem verified {facets : Fin n → List ZVec} {cuts0 cuts1 : Fin n → Fin n → Hint}
    (uniq : T.Unique) (rows : ∀ i, T.Local i (facets i))
    (pairs : ∀ i j, i ≠ j → T.PairOK i j (cuts0 i j) (cuts1 i j)) :
    Function.Injective (fun i => toPt (T.P i)) ∧
    Function.Injective (fun i => toPt (T.Q i)) ∧
    (∀ i, ∀ x ∈ T.pts i, x.2.2.2 = 0) ∧ SepCert T.pts := by
  refine ⟨fun i j eq => uniq.1 i j (inj_toPt eq), fun i j eq => uniq.2 i j (inj_toPt eq),
    ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i x hx
    obtain ⟨a, ha, rfl⟩ := (T.pts_iff i x).mp hx
    exact Int.cast_eq_zero.mpr ((rows i).2.2.2 a ha).2.1
  · intro i
    refine ⟨(T.sheet i).form, (T.sheet i).norm_pos (rows i).2.1, ?_⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (T.points_iff false i x).mp hx
    rw [Plane.eval]
    exact Int.cast_eq_zero.mpr ((rows i).2.2.2 a ha).1
  · intro i
    obtain ⟨hx, hy, hz⟩ := T.triple_mem i (rows i).1
    exact ⟨_, hx, _, hy, _, hz, tri_good (rows i).2.2.1⟩
  · intro i x hx
    obtain ⟨a, ha, rfl⟩ := (T.points_iff false i x).mp hx
    obtain ⟨v, _, supp⟩ := ((rows i).2.2.2 a ha).2.2.1
    refine ⟨(supporting v (T.p a)).form, ?_, ?_⟩
    · change (supporting v (T.p a)).form.eval (toPt (T.p a)) = 0
      rw [supporting_eval]
      simp [sub, dot]
    · intro y hy ne
      obtain ⟨c, hc, rfl⟩ := (T.points_iff false i y).mp hy
      rcases supp c hc with eq | pos
      · exact False.elim (ne (congrArg (fun k => toPt (T.P k)) eq.symm))
      · rw [supporting_eval]
        exact Int.cast_pos.mpr pos
  · intro i x hx y hy
    obtain ⟨a, ha, rfl⟩ := (T.pts_iff i x).mp hx
    obtain ⟨c, hc, rfl⟩ := (T.pts_iff i y).mp hy
    change sqDist (toPt (T.p a)) (toPt (T.p c)) = sqDist (toPt (T.q a)) (toPt (T.q c))
    rw [dist_cast, dist_cast, ((rows i).2.2.2 a ha).2.2.2 c hc]
  · intro b i j ne
    cases b
    · exact T.sep_real false i j (pairs i j ne).1
    · exact T.sep_real true i j (pairs i j ne).2.1
  · intro i j ne
    obtain ⟨a, ha, off⟩ := (pairs i j ne).2.2
    obtain ⟨hx, hy, hz⟩ := T.triple_mem i (rows i).1
    have hw : toPt (T.p a) ∈ Gate.points T.pts false j :=
      (T.points_iff false j _).mpr ⟨a, ha, rfl⟩
    refine ⟨_, Or.inl hx, _, Or.inl hy, _, Or.inl hz, _, Or.inr hw, ?_⟩
    rw [plane_volume]
    exact Int.cast_ne_zero.mpr off

end SmallLock.Table
end
