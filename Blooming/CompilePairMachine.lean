import CompilePairLegal

namespace FiniteDrawing.Compile.Serial
open Complexity Occurrence Sweep SaddleShell
open Computes

abbrev Body (V : Type) :=
  Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 → Block V 18
theorem bind_machine (f : ∀ z : Duo, Body (Wire z.1))
    (h : ∀ {p q u v t a : Marks}, Here p → Here q → Here u → Here v → Here t → Here a →
      Tests (fun z => f z (p z) (q z) (u z) (v z) (t z) (a z))) :
    Computes duo (fun z => form (names z) (bindSix (f z))) :=
  forall_machine names (h (slots_mark names 0 1 2) (slots_mark names 3 4 5)
    (slots_mark names 6 7 8) (slots_mark names 9 10 11)
    (slots_mark names 12 13 14) (slots_mark names 15 16 17))

def startFace (b : Bool) (z : Duo) := pinned z.1 false (pick b z)
def endFace (b : Bool) (z : Duo) := pinned z.1 true (pick b z)
def current (b : Bool) (z : Duo) := moving z.1 (pick b z)
def keepBody (z : Duo) : Body (Wire z.1) := fun p _ u v t _ =>
  imp (graphTest (startFace false z) (endFace false z) p t)
    (imp (graphTest (startFace true z) (endFace true z) p t)
      (imp (graphTest (startFace false z) (current false z) p u)
        (imp (graphTest (startFace true z) (current true z) p v) (agree u v))))
def safeBody (r : ContactPolicy) (z : Duo) : Body (Wire z.1) := fun p q u _ _ _ =>
  imp (graphTest (startFace false z) (current false z) p u)
    (imp (graphTest (startFace true z) (current true z) q u)
      (legalAt z.1 (pinned z.1 false) r z.2.1 z.2.2 p q))
def goalBody (z : Duo) : Body (Wire z.1) := fun p q u v t a =>
  imp (graphTest (startFace false z) (current false z) p u)
    (imp (graphTest (startFace true z) (current true z) q v)
      (imp (graphTest (startFace false z) (endFace false z) p t)
        (imp (graphTest (startFace true z) (endFace true z) q a) (iffF (agree u v) (agree t a)))))

theorem keep_machine : Computes duo (fun z => form (names z) (bindSix (keepBody z))) := by
  apply bind_machine
  intro p q u v t a hp _ hu hv ht _
  exact (graph false (some true) hp ht).implies ((graph true (some true) hp ht).implies
    ((graph false none hp hu).implies ((graph true none hp hv).implies (agree_machine names hu hv))))

theorem safe_machine (r : ContactPolicy) :
    Computes duo (fun z => form (names z) (bindSix (safeBody r z))) := by
  apply bind_machine
  intro p q u v t a hp hq hu _ _ _
  exact (graph false none hp hu).implies ((graph true none hq hu).implies (legal r hp hq))

theorem goal_machine : Computes duo (fun z => form (names z) (bindSix (goalBody z))) := by
  apply bind_machine
  intro p q u v t a hp hq hu hv ht ha
  exact (graph false none hp hu).implies ((graph true none hq hv).implies
    ((graph false (some true) hp ht).implies ((graph true (some true) hq ha).implies
      ((agree_machine names hu hv).iffTest (agree_machine names ht ha)))))

#print axioms keep_machine
#print axioms safe_machine
#print axioms goal_machine
end FiniteDrawing.Compile.Serial
