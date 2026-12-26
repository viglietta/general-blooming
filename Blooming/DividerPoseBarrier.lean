import DividerPoseBoard
import DividerFamily

noncomputable section
namespace FreeNet.Distributed.Twelve.Pose
open SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D} {P : Pose I}

def armL (P : Pose I) (Z : Scheme I) (S : Scale I r D) (i : Fin (groups I)) (c : Bool) :=
  (P.L (2*i.val)).arm ((Z.board S).row (Z.P.left (i,c))).i
    ((Z.board S).col (Z.P.right (i.castSucc,c))).i

def armR (P : Pose I) (Z : Scheme I) (S : Scale I r D) (i : Fin (groups I)) (c : Bool) :=
  (P.R (2*i.val+1)).arm ((Z.board S).row (Z.P.left (i,c))).i
    ((Z.board S).col (Z.P.right (i.succ,c))).i

def Closed (P : Pose I) (r D : ℝ) :=
  (∀ i : Fin (groups I), |(P.L (2*i.val)).sn| ≤ levels r D (2*i.val) ∧
    0 ≤ (P.L (2*i.val)).cs) ∧
  (∀ i : Fin (groups I), |(P.R (2*i.val+1)).sn| ≤ levels r D (2*i.val+1) ∧
    0 ≤ (P.R (2*i.val+1)).cs)

def Open (P : Pose I) (r D : ℝ) :=
  (∀ i : Fin (groups I), |(P.L (2*i.val)).sn| < levels r D (2*i.val) ∧
    0 < (P.L (2*i.val)).cs) ∧
  (∀ i : Fin (groups I), |(P.R (2*i.val+1)).sn| < levels r D (2*i.val+1) ∧
    0 < (P.R (2*i.val+1)).cs)

structure Prepared (P : Pose I) (Z : Scheme I) (S : Scale I r D) : Prop where
  ready : ∀ l k, (P.scene (Z.board S) l k).Ready D (levels r D)
  left : ∀ i, 49/100 ≤ P.armL Z S i false ∧ P.armL Z S i true ≤ -(49/100)
  right : ∀ i, P.armR Z S i false ≤ -(49/100) ∧ 49/100 ≤ P.armR Z S i true

theorem floor (S : Scale I r D) (m : ℕ) : r^45 ≤ levels r D m :=
  le_mul_of_one_le_right (pow_pos S.left.pos 45).le
    (one_le_pow₀ (show 1 ≤ 1000*D by linarith only [S.large]))

theorem ceiling (S : Scale I r D) {m : ℕ} (h : m ≤ 2*groups I) : levels r D m < 1 := by
  have g := S.small m h
  have a := mul_le_mul_of_nonneg_right S.large
    ((pow_pos S.left.pos 45).le.trans (floor S m))
  linarith only [g,a,S.left.drop 44 0]

theorem Prepared.contactL (h : P.Prepared Z S) (i : Fin (groups I))
    (wall : |(P.L (2*i.val)).sn| = levels r D (2*i.val)) :
    ¬(P.picture (Z.board S)).Safe := by
  obtain ⟨c,lever⟩ : ∃ c, (P.L (2*i.val)).sn*P.armL Z S i c ≤
      -(49/100)*levels r D (2*i.val) := by
    rcases le_total 0 (P.L (2*i.val)).sn with hs|hs
    · refine ⟨true,?_⟩
      rw [abs_of_nonneg hs] at wall
      rw [← wall,mul_comm (-(49/100):ℝ)]
      exact mul_le_mul_of_nonneg_left (h.left i).2 hs
    · refine ⟨false,?_⟩
      rw [abs_of_nonpos hs] at wall
      linarith only [mul_le_mul_of_nonpos_left (h.left i).1 hs,wall]
  let l := Z.P.left (i,c)
  let k := Z.P.right (i.castSucc,c)
  let C := P.scene (Z.board S) l k
  have m : C.m = 2*i.val+1 := by simp only [C,scene,l,Z.D.left_phase]
  have n : C.n = 2*i.val := by simp only [C,scene,k,Z.D.right_phase,Fin.val_castSucc]
  have b : (Z.board S).wall l k = levels r D (2*i.val) := by
    simp only [Scheme.board,l,k,Z.in_level]
  have test : Z.P.guard l k := ⟨i,c,rfl,.inl rfl⟩
  refine P.not_safe (Z.board S) l k
    (P.left_wall (Z.board S) l k (h.ready l k) test ?_ ?_ ?_ ?_)
  · exact m.trans (congrArg (·+1) n.symm)
  · exact b.trans (congrArg (levels r D) n.symm)
  · rw [b]; exact floor S _
  · simp only [scene,k,Z.D.right_phase,Fin.val_castSucc,Scheme.board,l,Z.in_level,armL] at lever ⊢
    exact lever

theorem Prepared.contactR (h : P.Prepared Z S) (i : Fin (groups I))
    (wall : |(P.R (2*i.val+1)).sn| = levels r D (2*i.val+1)) :
    ¬(P.picture (Z.board S)).Safe := by
  obtain ⟨c,lever⟩ : ∃ c, (P.R (2*i.val+1)).sn*P.armR Z S i c ≥
      (49/100)*levels r D (2*i.val+1) := by
    rcases le_total 0 (P.R (2*i.val+1)).sn with hs|hs
    · refine ⟨true,?_⟩
      rw [abs_of_nonneg hs] at wall
      rw [← wall,mul_comm (49/100:ℝ)]
      exact mul_le_mul_of_nonneg_left (h.right i).2 hs
    · refine ⟨false,?_⟩
      rw [abs_of_nonpos hs] at wall
      linarith only [mul_le_mul_of_nonpos_left (h.right i).1 hs,wall]
  let l := Z.P.left (i,c)
  let k := Z.P.right (i.succ,c)
  let C := P.scene (Z.board S) l k
  have m : C.m = 2*i.val+1 := by simp only [C,scene,l,Z.D.left_phase]
  have n : C.n = 2*i.val+1+1 := by
    simp only [C,scene,k,Z.D.right_phase,Fin.val_succ]
    omega
  have b : (Z.board S).wall l k = levels r D (2*i.val+1) := by
    simp only [Scheme.board,l,k,Z.out_level]
  have test : Z.P.guard l k := ⟨i,c,rfl,.inr rfl⟩
  refine P.not_safe (Z.board S) l k
    (P.right_wall (Z.board S) l k (h.ready l k) test ?_ ?_ ?_ ?_)
  · exact n.trans (congrArg (·+1) m.symm)
  · exact b.trans (congrArg (levels r D) m.symm)
  · rw [b]; exact floor S _
  · simp only [scene,l,Z.D.left_phase,Scheme.board,k,Z.out_level,armR] at lever ⊢
    exact lever

theorem real_cos {u v w : ℝ} (hc : u^2+v^2=1) (hu : |u| < w) (hw : w < 1) (hv : 0 ≤ v) :
    0 < v := by
  have e := abs_lt.mp (hu.trans hw)
  exact hv.lt_of_ne (by intro h; subst v; nlinarith only [hc,e])

theorem Prepared.internal (h : P.Prepared Z S) (box : P.Closed r D)
    (safe : (P.picture (Z.board S)).Safe) : P.Open r D := by
  constructor
  · intro i
    have a := (box.1 i).1.lt_of_ne (fun eq => h.contactL i eq safe)
    have e := (h.ready (Z.P.left (i,false)) (Z.P.right (i.castSucc,false))).leftPath
    have n : 2*i.val < (P.scene (Z.board S) (Z.P.left (i,false))
        (Z.P.right (i.castSucc,false))).m := by
      simp only [scene,Z.D.left_phase]
      omega
    exact ⟨a,real_cos (e.ok _ n).circle a (ceiling S (by omega)) (box.1 i).2⟩
  · intro i
    have a := (box.2 i).1.lt_of_ne (fun eq => h.contactR i eq safe)
    have e := (h.ready (Z.P.left (i,false)) (Z.P.right (i.succ,false))).rightPath
    have n : 2*i.val+1 < (P.scene (Z.board S) (Z.P.left (i,false))
        (Z.P.right (i.succ,false))).n := by
      simp only [scene,Z.D.right_phase,Fin.val_succ]
      omega
    exact ⟨a,real_cos (e.ok _ n).circle a (ceiling S (by omega)) (box.2 i).2⟩

theorem Prepared.logic (h : P.Prepared Z S) (safe : (P.picture (Z.board S)).Safe)
    {p : FreeNet.Distributed.Room (Bits I) (Rows I)} (hl : ∀ l, P.s l = readL p l) (hr : ∀ k, P.t k = readR p k) :
    misses (padded I) (selector I) (marked I) p := by
  intro l k a b test hs ht
  rw [← hl] at hs
  rw [← hr] at ht
  exact P.not_safe _ l k (P.ordinary _ l k (h.ready l k) test hs ht) safe

variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U]

omit [PreconnectedSpace U] in
theorem regions (P : U → Pose I) (r D : ℝ)
    (ls : ∀ i : Fin (groups I), Continuous fun x => ((P x).L (2*i.val)).sn)
    (lc : ∀ i : Fin (groups I), Continuous fun x => ((P x).L (2*i.val)).cs)
    (rs : ∀ i : Fin (groups I), Continuous fun x => ((P x).R (2*i.val+1)).sn)
    (rc : ∀ i : Fin (groups I), Continuous fun x => ((P x).R (2*i.val+1)).cs) :
    IsClosed {x | (P x).Closed r D} ∧ IsOpen {x | (P x).Open r D} := by
  constructor
  · simp only [Closed,Set.ofPred_and,Set.ofPred_forall]
    exact IsClosed.inter
      (isClosed_iInter fun i => (isClosed_le (ls i).abs continuous_const).inter
        (isClosed_le continuous_const (lc i)))
      (isClosed_iInter fun i => (isClosed_le (rs i).abs continuous_const).inter
        (isClosed_le continuous_const (rc i)))
  · simp only [Open,Set.ofPred_and,Set.ofPred_forall]
    exact IsOpen.inter
      (isOpen_iInter_of_finite fun i => (isOpen_lt (ls i).abs continuous_const).inter
        (isOpen_lt continuous_const (lc i)))
      (isOpen_iInter_of_finite fun i => (isOpen_lt (rs i).abs continuous_const).inter
        (isOpen_lt continuous_const (rc i)))

theorem necessary (Z : Scheme I) (S : Scale I r D) (P : U → Pose I)
    {p : U → FreeNet.Distributed.Room (Bits I) (Rows I)} (hc : Continuous p)
    (ls : ∀ i : Fin (groups I), Continuous fun x => ((P x).L (2*i.val)).sn)
    (lc : ∀ i : Fin (groups I), Continuous fun x => ((P x).L (2*i.val)).cs)
    (rs : ∀ i : Fin (groups I), Continuous fun x => ((P x).R (2*i.val+1)).sn)
    (rc : ∀ i : Fin (groups I), Continuous fun x => ((P x).R (2*i.val+1)).cs)
    (hl : ∀ x l, (P x).s l = readL (p x) l) (hr : ∀ x k, (P x).t k = readR (p x) k)
    (ready : ∀ x, ClosedBox (p x) → (P x).Closed r D → (P x).Prepared Z S)
    (safe : ∀ x, ClosedBox (p x) → (P x).Closed r D → ((P x).picture (Z.board S)).Safe)
    {s t : U} (hs : ClosedBox (p s)) (bs : (P s).Closed r D)
    (ha : Completes (bits (p s)) (init I)) (ht : ¬ (Interior (p t) ∧ (P t).Open r D)) :
    I.canReverse := by
  obtain ⟨cl,op⟩ := regions P r D ls lc rs rc
  apply (Twelve.reach I).mp
  apply escape (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    (GuardPadding.certificate (ForkTransfer.G I) _ _ (key := Distributed.key I) (key_complete I))
    hc ((box_closed hc).inter cl) ((inside_open hc).inter op)
    _ _ _ _ (s:=s) (t:=t) ⟨hs,bs⟩ ha ht
  · exact fun _ h => ⟨Interior.closed h.1,fun i => ⟨(h.2.1 i).1.le,(h.2.1 i).2.le⟩,
      fun i => ⟨(h.2.2 i).1.le,(h.2.2 i).2.le⟩⟩
  · exact fun _ h => h.1
  · intro x h out inside
    exact out ⟨inside,(ready x h.1 h.2).internal h.2 (safe x h.1 h.2)⟩
  · exact fun x h => (ready x h.1 h.2).logic (safe x h.1 h.2) (hl x) (hr x)

#print axioms necessary

#print axioms Prepared.internal
#print axioms Prepared.logic
end FreeNet.Distributed.Twelve.Pose
