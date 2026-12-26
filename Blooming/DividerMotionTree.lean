import DividerMotionJoint

noncomputable section
namespace SaddleShell.DividerMotion
open Set
variable {μ t u v : ℝ} {A : Plate μ t} {L : List Joint} {J : Joint}

theorem Plate.Mark.moving_tube (p : A.Mark) (hL : Shallow L u) (J : Joint) :
    ∃ P ∈ A.front, sqDist (run t p.rear u (J::L) (p.openAt 0))
      (run t false u (J::L) P) ≤ (20*radius μ)^2 := by
  have ht := A.thick
  have hr := radius_pos A.F.small.1
  obtain ⟨P,hP,hb⟩ := p.tube (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩)
  refine ⟨P,hP,?_⟩
  cases p.rear
  · rw [run_rigid]
    linarith [sq_nonneg (radius μ)]
  · have hJ := J.free_cost ht u (p.openAt 0)
    rw [← J.rotate_rigid t false u] at hb
    have hc := add_cost (by positivity) (by positivity) hJ hb
    rw [← run_rigid t false u L] at hc
    have h := add_cost (by positivity) (by positivity)
      (hL.bound ht (J.rotate t true u (p.openAt 0))) hc
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith [A.small]) _)

variable {ι : Type*}

structure Tree (ι : Type*) (μ t : ℝ) where
  plate : ι → Plate μ t
  hub : ι
  noBridge : ∀ i, i ≠ hub → (plate i).fixed = none
  edge : ι → ι → Prop
  parent : ∀ j, j ≠ hub → ∃ i, edge i j
  joint : ι → Joint
  path : ι → List Joint
  root : path hub = []
  path_eq : ∀ i j, edge i j → path j = joint j :: path i
  fit : ∀ i j, edge i j → (joint j).Fit (plate i) (plate j)
  η : ℝ
  far : 100*μ < η

namespace Tree
variable {i j : ι}
variable (T : Tree ι μ t)
def remote (i j : ι) := i ≠ j ∧ ¬T.edge i j ∧ ¬T.edge j i
def frontAt (u : ℝ) (i : ι) := run t false u (T.path i)
def carry (u : ℝ) {i : ι} (p : (T.plate i).Mark) := run t p.rear u (T.path i) (p.openAt 0)

structure Safe (u : ℝ) : Prop where
  active : ∀ i j, T.edge i j → Active (T.joint j).start ((T.joint j).angle u)
  shallow : ∀ i j, T.edge i j → Shallow (T.path i) u
  clear : ∀ i j, T.remote i j → ∀ P ∈ (T.plate i).front, ∀ Q ∈ (T.plate j).front,
    T.η^2 ≤ sqDist (T.frontAt u i P) (T.frontAt u j Q)
  foot : ∀ i, i ≠ T.hub → ∀ P ∈ (T.plate T.hub).foot, ∀ Q ∈ (T.plate i).front,
    T.η^2 ≤ sqDist P (T.frontAt u i Q)

@[simp] theorem start (p : (T.plate i).Mark) : T.carry 0 p = p.openAt 0 :=
  run_zero _ _ _ _

@[simp] theorem fixed_hub (p : (T.plate T.hub).Mark) (u : ℝ) :
    T.carry u p = p.openAt 0 := by rw [carry,T.root,run]

theorem cont (p : (T.plate i).Mark) : Continuous (fun u => T.carry u p) :=
  run_cont _ _ _ _ continuous_const

theorem rigid (p q : (T.plate i).Mark) (hm : p.mode = q.mode) (hr : p.rear = q.rear)
    (u : ℝ) : sqDist (T.carry u p) (T.carry u q) = sqDist (p.openAt 1) (q.openAt 1) := by
  rw [carry,carry,hr,run_rigid]
  exact p.rigid q hm ⟨le_rfl,zero_le_one⟩

theorem tube (h : T.Safe u) (p : (T.plate i).Mark) :
    ∃ P ∈ (T.plate i).front, sqDist (T.carry u p) (T.frontAt u i P) ≤
      (20*radius μ)^2 := by
  by_cases e : i = T.hub
  · subst i
    obtain ⟨P,hP,hb⟩ := p.tube (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩)
    refine ⟨P,hP,?_⟩
    rw [T.fixed_hub,frontAt,T.root,run]
    linarith [sq_nonneg (radius μ)]
  obtain ⟨j,hj⟩ := T.parent _ e
  unfold carry frontAt
  rw [T.path_eq _ _ hj]
  exact p.moving_tube (h.shallow _ _ hj) _

theorem separated (h : T.Safe u) (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (hr : T.remote i j) : T.carry u p ≠ T.carry u q := by
  obtain ⟨P,hP,hp⟩ := T.tube h p
  obtain ⟨Q,hQ,hq⟩ := T.tube h q
  exact leaf_tubes (T.plate i).F.small T.far (h.clear i j hr P hP Q hQ) hp hq

theorem ordinary (p : (T.plate i).Mark) (hi : i ≠ T.hub) : p.ordinary := by
  by_contra h
  obtain ⟨_,k,hk,_⟩ := p.sloping h
  rw [T.noBridge _ hi] at hk
  contradiction

theorem sloping (h : T.Safe u) (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (hne : i ≠ j) (he : T.carry u p = T.carry u q) : p.ordinary := by
  by_cases hi : i = T.hub
  · subst i
    by_contra hp
    obtain ⟨P,hP,hp⟩ := p.bridge_tube hp
    obtain ⟨Q,hQ,hq⟩ := T.tube h q
    rw [T.fixed_hub] at he
    exact leaf_tubes (T.plate T.hub).F.small T.far
      (h.foot _ hne.symm P hP Q hQ) (by linarith [sq_nonneg (radius μ)]) hq he
  exact T.ordinary p hi

theorem same (h : T.Safe u) (p q : (T.plate i).Mark)
    (he : T.carry u p = T.carry u q) : ∀ w, T.carry w p = T.carry w q := by
  by_cases hi : i = T.hub
  · subst i
    simp only [T.fixed_hub] at he ⊢
    exact fun _ => he
  obtain ⟨j,hj⟩ := T.parent _ hi
  unfold carry at he ⊢
  rw [T.path_eq _ _ hj] at he
  obtain ⟨hr,hp⟩ := (T.fit _ _ hj).matching p q (T.ordinary p hi) (T.ordinary q hi)
    (h.active _ _ hj) (h.shallow _ _ hj) he
  intro w
  rw [hr,hp]

theorem neighbors (h : T.Safe u) (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (hne : i ≠ j) (hadj : T.edge i j) (he : T.carry u p = T.carry u q) :
    ∀ w, T.carry w p = T.carry w q := by
  have hp := T.sloping h p q hne he
  have hq := T.sloping h q p hne.symm he.symm
  unfold carry at he ⊢
  rw [T.path_eq _ _ hadj] at he
  intro w
  rw [T.path_eq _ _ hadj]
  exact ((T.fit _ _ hadj).active p q hp hq (h.active _ _ hadj) (h.shallow _ _ hadj) he).2.1 w

theorem contact (h : T.Safe u) (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (he : T.carry u p = T.carry u q) : ∀ w, T.carry w p = T.carry w q := by
  by_cases hij : i = j
  · subst j
    exact T.same h p q he
  by_cases ha : T.edge i j
  · exact T.neighbors h p q hij ha he
  by_cases hb : T.edge j i
  · exact fun w => (T.neighbors h q p (Ne.symm hij) hb he.symm w).symm
  exact (T.separated h p q ⟨hij,ha,hb⟩ he).elim

theorem opening (h : T.Safe 0) (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (hv : v ∈ Ico (0:ℝ) 1) (he : p.openAt v = q.openAt v) :
    ∀ w, p.openAt w = q.openAt w := by
  by_cases hij : i = j
  · subst j
    exact (p.contact q hv he).2.2
  by_cases ha : T.edge i j
  · exact ((T.fit _ _ ha).opening p q hv he).1
  by_cases hb : T.edge j i
  · exact fun w => (((T.fit _ _ hb).opening q p hv he.symm).1 w).symm
  obtain ⟨P,hP,hp⟩ := p.tube (show v ∈ UnitRange from ⟨hv.1,hv.2.le⟩)
  obtain ⟨Q,hQ,hq⟩ := q.tube (show v ∈ UnitRange from ⟨hv.1,hv.2.le⟩)
  have hd := h.clear _ _ ⟨hij,ha,hb⟩ P hP Q hQ
  simp only [frontAt,run_zero] at hd
  exact (leaf_tubes (T.plate i).F.small T.far hd (by linarith [sq_nonneg (radius μ)])
    (by linarith [sq_nonneg (radius μ)]) he).elim

theorem constant (h : T.Safe u) (h0 : T.Safe 0)
    (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (he : T.carry u p = T.carry u q) :
    (∀ w, p.openAt w = q.openAt w) ∧ (∀ w, T.carry w p = T.carry w q) := by
  have hc := T.contact h p q he
  have hi := hc 0
  rw [T.start,T.start] at hi
  exact ⟨T.opening h0 p q ⟨le_rfl,zero_lt_one⟩ hi,hc⟩
end Tree

#print axioms Tree.constant
#print axioms Tree.opening
#print axioms Tree.tube
end SaddleShell.DividerMotion
