import SolverPairedWidths
import DividerMotionBlueprint

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open SaddleShell SaddleShell.DividerMotion
open SaddleKin (V)
open scoped Classical
set_option maxHeartbeats 500000

namespace Rim

variable {ι : Type} (R : Blueprint ι) (μ : ℝ)

def inherited (i : ι) (k : (R.panel i).Edge) (b : Bool) : Prop :=
  ∃ j, ∃ h : R.edge j i, (R.pair j i h).far b = k

def weight (i : ι) (k : (R.panel i).Edge) (b : Bool) : ℝ :=
  if inherited R i k b then 1 else 0

theorem edge_iff {i j : ι} (h : R.edge i j) (k : (R.panel j).Edge) (b : Bool) :
    inherited R j k b ↔ (R.pair i j h).far b = k := by
  constructor
  · rintro ⟨u,e,d⟩
    obtain rfl := R.unique _ _ _ e h
    exact d
  exact fun e => ⟨i,h,e⟩

theorem root_none (k : (R.panel R.hub).Edge) (b : Bool) :
    ¬ inherited R R.hub k b := by
  rintro ⟨i,h,_⟩
  have e := R.path_eq _ _ h
  rw [R.root] at e
  contradiction

def memory (i : ι) : V :=
  if h : i = R.hub then ⟨0,0,0⟩ else
    let j := (R.parent i h).choose
    let p := R.pair j i (R.parent i h).choose_spec
    ⟨R.value μ i (p.far false),R.value μ i (p.far true),0⟩

theorem memory_edge {i j : ι} (h : R.edge i j) :
    memory R μ j =
      ⟨R.value μ j ((R.pair i j h).far false),R.value μ j ((R.pair i j h).far true),0⟩ := by
  have ne : j ≠ R.hub := by
    intro e
    subst j
    have k := R.path_eq _ _ h
    rw [R.root] at k
    contradiction
  rw [memory,dite_eq_right ne]
  have e := (R.parent j ne).choose_spec
  obtain rfl := R.unique _ _ _ h e
  rfl

def initial (i : ι) (k : (R.panel i).Edge) :=
  (1 - weight R i k false - weight R i k true) * width μ

def read (i : ι) (k : (R.panel i).Edge) (v : V) :=
  weight R i k false * v.x + weight R i k true * v.y + initial R μ i k

theorem restore (i : ι) (k : (R.panel i).Edge) (e : R.hinge i k = none) :
    read R μ i k (memory R μ i) = R.value μ i k := by
  by_cases a : ∃ j, R.inherits i k j
  · obtain ⟨j,h,b,rfl⟩ := a
    rw [read,initial,memory_edge _ _ h]
    have u (c : Bool) : weight R i ((R.pair j i h).far b) c =
        if c = b then 1 else 0 := by
      simp only [weight,edge_iff R h,(R.pair j i h).far_inj.eq_iff]
    rw [u,u]
    cases b <;> simp
  have u (b : Bool) : weight R i k b = 0 := by
    unfold weight
    apply ite_eq_right
    rintro ⟨j,h,hb⟩
    exact a ⟨j,h,b,hb⟩
  have z : R.offsets.source ⟨i,k⟩ = none := dite_eq_right a
  rw [read,initial,u,u,Blueprint.value,e,R.offsets.unprescribed z]
  simp

#print axioms restore
end Rim
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
