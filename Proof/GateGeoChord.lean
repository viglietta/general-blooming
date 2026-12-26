import GateGeoCover
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word}

open Set

def left (v : Env 4) : Env 8 := Fin.append v (0 : Env 4)
def right (v : Env 4) : Env 8 := Fin.append (0 : Env 4) v
def together (v : Env 4) : Env 8 := Fin.append v v

theorem dot_pair (a b v w : Env 4) :
    Compile.dot (Fin.append a b) (Fin.append v w) =
      Compile.dot a v + Compile.dot b w := by
  have e (u y : Env 4) : Fin.append u y =
      ![u 0,u 1,u 2,u 3,y 0,y 1,y 2,y 3] := by funext i;fin_cases i <;> rfl
  rw [e,e]
  simp only [Compile.dot,Fin.sum_univ_succ]
  simp
  ring

def bundle (A B : Set (Env 4)) := left '' A ∪ right '' A ∪ together '' B

theorem test (A B : Set (Env 4)) (d : Env 4) :
    positive (bundle A B) ({left unit} ∪ {right unit} ∪ {left (-d)}) ↔
    ∃ p q, (cone A p ∧ cone A q) ∧ cone B (p+q) ∧
      (0 < p 0 ∧ 0 < q 0) ∧ Compile.dot d p < 0 := by
  have e : ∀ P : Env 8 → Prop, (∃ v, P v) ↔ ∃ p q : Env 4, P (Fin.append p q) := by
    intro P
    constructor
    · rintro ⟨v,h⟩
      exact ⟨fun j => v (Fin.castAdd 4 j),fun j => v (Fin.natAdd 4 j),
        by rw [Fin.append_castAdd_natAdd];exact h⟩
    exact fun ⟨_,_,h⟩ => ⟨_,h⟩
  have z (w : Env 4) : Compile.dot 0 w = 0 := by simp [Compile.dot]
  have neg (w : Env 4) : Compile.dot (-d) w = -Compile.dot d w := by
    simp [Compile.dot,Finset.sum_neg_distrib]
  rw [positive,e]
  simp only [bundle,cone_union]
  simp [left,right,together,cone,or_imp,forall_and,dot_pair,z,dot_add,neg,and_assoc]
  simp only [and_assoc,and_left_comm,and_comm]

theorem tags (p q : Point) {a b : ℝ} (h : 0 < a+b) :
    a • tag p+b • tag q = (a+b) • tag (mix3 p q (b/(a+b))) := by
  funext i
  fin_cases i <;> simp [tag,mix3] <;> field_simp <;> ring

def Chord (A B : Set Point) :=
  ∀ p ∈ A, ∀ q ∈ A, ∀ t ∈ Ioo (0:ℝ) 1, mix3 p q t ∈ B → p ∈ B

theorem chord (A B : Set Point) (h : A.Finite) (g : B.Finite) :
    (∀ d ∈ hullRows B, ¬positive (bundle (hullRows A) (hullRows B))
      ({left unit} ∪ {right unit} ∪ {left (-d)})) ↔
      Chord (convexHull ℝ A) (convexHull ℝ B) := by
  simp only [test]
  constructor
  · intro e p hp q hq t ht hm
    apply (hull_iff g _).mpr
    intro d hd
    refine le_of_not_gt (fun o => e d hd ?_)
    have y : 0 < 1-t := sub_pos.mpr ht.2
    have w : 0 < 1-t+t := by linarith
    refine ⟨(1-t) • tag p,t • tag q,
      ⟨(cone_smul _ _ y).mpr ((hull_iff h _).mp hp),
      (cone_smul _ _ ht.1).mpr ((hull_iff h _).mp hq)⟩,?_,?_,?_⟩
    · rw [tags p q w,cone_smul _ _ w,sub_add_cancel,div_one]
      exact (hull_iff g _).mp hm
    · simpa [tag] using And.intro y ht.1
    rw [dot_smul]
    exact mul_neg_of_pos_of_neg y o
  rintro c d hd ⟨u,v,⟨a,b⟩,w,⟨l,r⟩,o⟩
  obtain ⟨p,f⟩ := normalize l
  obtain ⟨q,y⟩ := normalize r
  have m := add_pos l r
  have t : v 0 / (u 0+v 0) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos r m,(div_lt_one m).mpr (by linarith)⟩
  rw [f,cone_smul _ _ l,←hull_iff h] at a
  rw [y,cone_smul _ _ r,←hull_iff h] at b
  rw [f,y,tags p q m,cone_smul _ _ m,←hull_iff g] at w
  have i := (hull_iff g _).mp (c p a q b _ t w) _ hd
  rw [f,dot_smul] at o
  exact o.not_ge (mul_nonneg l.le i)

theorem second {A B : Set Point} (c : Chord A B) {p q : Point} {t : ℝ}
    (hp : p ∈ A) (hq : q ∈ A) (ht : t ∈ Ioo (0:ℝ) 1) (m : mix3 p q t ∈ B) : q ∈ B := by
  have e : mix3 q p (1-t) = mix3 p q t := by ext <;> simp [mix3] <;> ring
  exact c _ hq _ hp _ ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩ (e.symm ▸ m)

theorem corner (A : Set Point) (p : Point) :
    (p ∈ A ∧ Chord A {p}) ↔ IsCorner A p := by
  constructor
  · rintro ⟨a,c⟩
    exact ⟨a,fun _ hp _ hq _ ht hm =>
      ⟨c _ hp _ hq _ ht hm,second c hp hq ht hm⟩⟩
  exact fun h => ⟨h.1,fun x hp y hq t ht hm => (h.2 _ hp _ hq _ ht hm).1⟩

theorem proper {A B : Set Point} (h : Convex ℝ A) (g : Convex ℝ B) :
    (¬ A ⊆ B) ∧ Chord A B ↔ ProperFace A (A ∩ B) := by
  constructor
  · rintro ⟨a,c⟩
    refine ⟨⟨inter_subset_left,fun u => a (u.trans inter_subset_right)⟩,h.inter g,?_⟩
    intro p hp q hq t ht hm
    exact ⟨⟨hp,c _ hp _ hq _ ht hm.2⟩,⟨hq,second c hp hq ht hm.2⟩⟩
  rintro ⟨a,_,c⟩
  refine ⟨fun u => a.2 (fun _ x => ⟨x,u x⟩),?_⟩
  intro p hp q hq t ht hm
  have l : mix3 p q t ∈ A :=
    h hp hq (sub_pos.mpr ht.2).le ht.1.le (sub_add_cancel 1 t)
  exact (c _ hp _ hq _ ht ⟨l,hm⟩).1.2

theorem Row.app {p q : X → Env 4} (a : Row s p) (b : Row s q) :
    Row s (fun x => Fin.append (p x) (q x)) := by
  intro i
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left];exact a i
  | right i => simp only [Fin.append_right];exact b i

theorem Rows.bundle {A B : X → Set (Env 4)} (a : Rows s A) (b : Rows s B) :
    Rows s (fun x => Gate.bundle (A x) (B x)) :=
  ((a.image (K:=Row) (fun _ => left) (fun _ _ _ h => h.app (Row.zero _ 4))).union
    (a.image (K:=Row) (fun _ => right) (fun _ _ _ h => (Row.zero _ 4).app h))).union
    (b.image (K:=Row) (fun _ => together) (fun _ _ _ h => h.app h))

variable {A B : X → Set Point} {p : X → Point}

theorem Cloud.chord (h : Cloud s A) (g : Cloud s B) :
    Can s (fun x => Chord (convexHull ℝ (A x)) (convexHull ℝ (B x))) := by
  apply Can.change (g.hull.all (fun x d => ¬positive (bundle (hullRows (A x)) (hullRows (B x)))
    ({left unit} ∪ {right unit} ∪ {left (-d)})) ?_)
  · exact fun x => Gate.chord _ _ (h.finite x) (g.finite x)
  intro Y t f u d p _
  have a : Row t (fun _ => left unit) := (Row.unit t).app (Row.zero t 4)
  have b : Row t (fun _ => right unit) := (Row.zero t 4).app (Row.unit t)
  have c : Row t (fun x => left (-d x)) := p.neg.app (Row.zero t 4)
  exact (Rows.positive ((h.hull.bundle g.hull).lift u)
    (((Rows.single a).union (Rows.single b)).union (Rows.single c))).no

theorem Cloud.proper (h : Cloud s A) (g : Cloud s B) :
    Can s (fun x => ProperFace (convexHull ℝ (A x))
      (convexHull ℝ (A x) ∩ convexHull ℝ (B x))) :=
  ((h.subset g).no.both (h.chord g)).change fun _ =>
    Gate.proper (convex_convexHull _ _) (convex_convexHull _ _)

theorem Cloud.corner (h : Cloud s A) (a : Coord s p) :
    Can s (fun x => IsCorner (convexHull ℝ (A x)) (p x)) :=
  ((h.inside a).both (h.chord (Cloud.single a))).change fun _ => by
    rw [convexHull_singleton,Gate.corner]

#print axioms Cloud.corner
#print axioms Cloud.proper
end ContinuousBlooming.Drawings.Integer.Gate
end
