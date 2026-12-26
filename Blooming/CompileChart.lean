import CompileState

namespace FiniteDrawing.Compile
open Sweep SaddleShell Occurrence
variable {V : Type} (x : Binary.File)

structure Chart (x : Binary.File) (V : Type) where
  fixed : QF V
  a : Corners (V:=V) x
  b : Corners (V:=V) x
  y : Corners (V:=V) x

namespace Chart
variable {x} (F : Chart x V)
def ends (t : Bool) : QF V := .both F.fixed (equalTest x (if t then F.b else F.a) F.y)
def space (r : ContactPolicy) (s : Bool) : QF V :=
  .both F.fixed (stateTest x F.a F.b F.y r s)
noncomputable def read (z : V → ℝ) : State x := view z x F.y

structure Valid (lift : State x → V → ℝ) : Prop where
  forward : Continuous lift
  back : Continuous F.read
  recover : ∀ y, F.read (lift y) = y
  pins : ∀ z, holds (Poly.ev z) F.fixed ↔ z = lift (F.read z)
  initial : ∀ y, view (lift y) x F.a = start x
  final : ∀ y, view (lift y) x F.b = finish x

variable {lift : State x → V → ℝ}

theorem ends_iff (h : F.Valid lift) (t : Bool) (z : V → ℝ) :
    holds (Poly.ev z) (F.ends t) ↔ z = lift (if t then finish x else start x) := by
  rw [ends,both_ok,h.pins,equal_ok]
  constructor
  · rintro ⟨a,b⟩
    refine a.trans (congrArg lift ?_)
    change F.read z = _ at b
    rw [b]
    conv_lhs => arg 1; rw [a]
    cases t
    · exact h.initial _
    · exact h.final _
  rintro rfl
  change _ ∧ F.read _ = _
  rw [h.recover]
  cases t
  · exact ⟨rfl,(h.initial _).symm⟩
  · exact ⟨rfl,(h.final _).symm⟩

theorem space_iff (h : F.Valid lift) (r : ContactPolicy) (s : Bool) (z : V → ℝ) :
    holds (Poly.ev z) (F.space r s) ↔ z = lift (F.read z) ∧
    Occurrence.Affine.test x r s (start x) (finish x) (F.read z) := by
  rw [space,both_ok,h.pins,state_ok]
  apply and_congr_right
  intro e
  rw [show view z x F.a = start x from (congrArg (fun u => view u x F.a) e).trans (h.initial _),
    show view z x F.b = finish x from (congrArg (fun u => view u x F.b) e).trans (h.final _)]
  rfl

theorem path_iff (h : F.Valid lift) (r : ContactPolicy) (s : Bool) :
    JoinedIn {z | holds (Poly.ev z) (F.space r s)} (lift (start x)) (lift (finish x)) ↔
      @Occurrence.Affine.query x (storageTopology x) r s := by
  let _ : TopologicalSpace (Storage x) := storageTopology x
  simp only [Occurrence.Affine.query,endpoint_eq,Set.mem_singleton_iff,
    exists_eq_left,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · intro path
    let f : (V → ℝ) → Storage x × State x := fun z => (constants x,F.read z)
    have cf : Continuous f := continuous_const.prodMk h.back
    have eq (y : State x) : f (lift y) = (constants x,y) := by simp [f,h.recover]
    rw [← eq,← eq]
    apply (path.map cf.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    simp only [Occurrence.Affine.records,Set.mem_ofPred_eq,f,forced,read_start,read_finish]
    exact ⟨trivial,((F.space_iff h r s z).mp hz).2⟩
  intro path
  have cf : Continuous (fun u : Storage x × State x => lift u.2) := h.forward.comp continuous_snd
  apply (path.map cf.continuousOn).mono
  rintro _ ⟨⟨z,y⟩,hy,rfl⟩
  change holds (Poly.ev (lift y)) _
  rw [F.space_iff h,h.recover]
  obtain ⟨fix,ok⟩ := hy
  dsimp at fix ok
  rw [(forced x z).mp fix,read_start,read_finish] at ok
  exact ⟨rfl,ok⟩

#print axioms path_iff
end Chart
end FiniteDrawing.Compile
