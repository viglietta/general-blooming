import CoordQuery
import CoordSeparationLift

noncomputable section
namespace FiniteDrawing.Occurrence.Affine
open SaddleShell Separation

variable (x : Binary.File)

def congruent (a y : State x) :=
  ∀ d j k, sqDist (y d j) (y d k) = sqDist (a d j) (a d k)

def keep (a b y : State x) :=
  ∀ d e, ∀ P Z, Graph (a d) (b d) P Z → Graph (a e) (b e) P Z →
    ∀ X Y, Graph (a d) (y d) P X → Graph (a e) (y e) P Y → X = Y

def safe (a y : State x) (r : ContactPolicy) :=
  ∀ d e, ∀ P Q X, Graph (a d) (y d) P X → Graph (a e) (y e) Q X →
    policy x a r d e P Q

def matchTarget (a b y : State x) :=
  ∀ d e, ∀ P Q X Y, Graph (a d) (y d) P X → Graph (a e) (y e) Q Y →
    ∀ Z W, Graph (a d) (b d) P Z → Graph (a e) (b e) Q W → (X = Y ↔ Z = W)

def test (r : ContactPolicy) (s : Bool) (a b y : State x) :=
  congruent x a b ∧ congruent x a y ∧
    (if s then y = a ∨ (keep x a b y ∧ safe x a y r ∧ matchTarget x a b y)
     else keep x a b y ∧ safe x a y r)

def records (r : ContactPolicy) (s : Bool) :=
  {p : Storage x × State x | gates x p.1 ∧
    test x r s (readPoint x p.1 false) (readPoint x p.1 true) p.2}

variable {a b y : State x}

theorem graph (hy : congruent x a y) (d : Face x) (P X : Point) :
    Graph (a d) (y d) P X ↔ inside x a d P ∧ image x a y d P X := by
  rw [graph_iff (hy d),range_iff]
  rfl

theorem ordinary (hb : congruent x a b) (hy : congruent x a y) (r : ContactPolicy) :
    keep x a b y ∧ safe x a y r ↔ admissible x a b y r := by
  simp only [keep,safe,graph x hb,graph x hy]
  constructor
  · rintro ⟨hk,hs⟩
    refine ⟨hy,?_,?_⟩
    · intro d e P hd he Z hdZ heZ X Y hdX heY
      exact hk d e P Z ⟨hd,hdZ⟩ ⟨he,heZ⟩ X Y ⟨hd,hdX⟩ ⟨he,heY⟩
    · intro d e P hd Q he X hdX heX
      exact hs d e P Q X ⟨hd,hdX⟩ ⟨he,heX⟩
  · rintro ⟨_,hk,hs⟩
    constructor
    · intro d e P Z hdZ heZ X Y hdX heY
      exact hk d e P hdZ.1 heZ.1 Z hdZ.2 heZ.2 X Y hdX.2 heY.2
    · intro d e P Q X hdX heX
      exact hs d e P hdX.1 Q heX.1 X hdX.2 heX.2

theorem target (hb : congruent x a b) (hy : congruent x a y) :
    matchTarget x a b y ↔ contact x a b y := by
  simp only [matchTarget,graph x hb,graph x hy]
  constructor
  · intro h d e P hd Q he X Y hdX heY Z W hdZ heW
    exact h d e P Q X Y ⟨hd,hdX⟩ ⟨he,heY⟩ Z W ⟨hd,hdZ⟩ ⟨he,heW⟩
  · intro h d e P Q X Y hdX heY Z W hdZ heW
    exact h d e P hdX.1 Q heY.1 X Y hdX.2 heY.2 Z W hdZ.2 heW.2

theorem rigid_of_test {r : ContactPolicy} {s : Bool} (h : Occurrence.test x r s a b y) :
    congruent x a y := by
  cases s
  · exact h.1
  · change y = a ∨ _ at h
    rcases h with rfl | h
    · exact fun _ _ _ => rfl
    exact h.1.1

theorem test_iff (r : ContactPolicy) (s : Bool) (a b y : State x) :
    test x r s a b y ↔ congruent x a b ∧ Occurrence.test x r s a b y := by
  unfold test
  apply and_congr_right
  intro hb
  have aux (hy : congruent x a y) :
      (if s then y = a ∨ (keep x a b y ∧ safe x a y r ∧ matchTarget x a b y)
       else keep x a b y ∧ safe x a y r) ↔ Occurrence.test x r s a b y := by
    rw [← and_assoc (a := keep x a b y),ordinary x hb hy,target x hb hy]
    rfl
  exact ⟨fun h => (aux h.1).mp h.2,fun h =>
    ⟨rigid_of_test x h,(aux (rigid_of_test x h)).mpr h⟩⟩

theorem mem_records (r : ContactPolicy) (s : Bool) (p : Storage x × State x) :
    p ∈ records x r s ↔
      p ∈ Occurrence.records x r s ∧ congruent x (start x) (finish x) := by
  simp only [records,Occurrence.records,Set.mem_ofPred_eq,forced,test_iff,and_assoc]
  apply and_congr_right
  intro h
  rw [h,read_start,read_finish,and_comm]

variable [TopologicalSpace (Storage x)]

def query (r : ContactPolicy) (s : Bool) :=
  ∃ p ∈ endpoint x false, ∃ q ∈ endpoint x true, JoinedIn (records x r s) p q

theorem query_eq (r : ContactPolicy) (s : Bool) :
    query x r s ↔ Occurrence.query x r s := by
  constructor
  · rintro ⟨p,hp,q,hq,h⟩
    exact ⟨p,hp,q,hq,h.mono (fun u hu => ((mem_records x r s u).mp hu).1)⟩
  · rintro ⟨p,hp,q,hq,h⟩
    have rigid : congruent x (start x) (finish x) := by
      have hq' := rigid_of_test x h.target_mem.2
      rw [hq.2,(forced x q.1).mp hq.1,read_start,read_finish] at hq'
      exact hq'
    exact ⟨p,hp,q,hq,h.mono (fun u hu => (mem_records x r s u).mpr ⟨hu,rigid⟩)⟩

theorem query_iff (r : ContactPolicy) (s : Bool) :
    query x r s ↔ if s then (∃ M : Motion (Binary.data x) r, M.Strict)
      else Binary.language r (Binary.code x) :=
  (query_eq x r s).trans (Occurrence.query_iff x r s)

def onWord (r : ContactPolicy) (s : Bool) (w : Complexity.Word) : Prop :=
  ∃ f, FreeNet.Physical.Drawing.decodeFile w = some f ∧
    @query f (storageTopology f) r s

theorem onWord_eq (r : ContactPolicy) (s : Bool) (w : Complexity.Word) :
    onWord r s w ↔ Occurrence.onWord r s w := by
  simp only [onWord,Occurrence.onWord,query_eq]

theorem onWord_iff (r : ContactPolicy) (s : Bool) (w : Complexity.Word) :
    onWord r s w ↔ ∃ f, Binary.code f = w ∧
      ∃ M : Motion (Binary.data f) r, s = true → M.Strict :=
  (onWord_eq r s w).trans (Occurrence.onWord_iff r s w)

theorem ordinary_iff (r : ContactPolicy) (w : Complexity.Word) :
    onWord r false w ↔ Binary.language r w :=
  (onWord_eq r false w).trans (Occurrence.ordinary_iff r w)

#print axioms onWord_iff
#print axioms ordinary_iff
#print axioms query_iff
end FiniteDrawing.Occurrence.Affine
