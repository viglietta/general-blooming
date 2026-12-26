import DevelopMesh
import EffectivePlaneChain

namespace SaddleMount.Develop.Surface
open ExplicitNormal EffectivePlane

structure Seed where
  start : Plane
  steps : List Link

def Seed.value (s : Seed) := chain s.steps s.start
def Seed.fits (s : Seed) (k N : ℕ) :=
  planeBound k s.start ∧ 2^s.steps.length ≤ N ∧ ∀ e ∈ s.steps, Link.bounded k e

inductive Spine where
  | root (plane : Seed)
  | edge (face side : Seed) (parent : Spine)

def Spine.top : Spine → Seed
  | .root f => f
  | .edge f _ _ => f

def joint (f b : Seed) (p : Spine) : Hinge :=
  ⟨meet f.value p.top.value b.value, f.value.1, p.top.value.1⟩

def Spine.path : Spine → List Hinge
  | .root _ => []
  | .edge f b p => joint f b p :: p.path

def Spine.sound (o : V) : Spine → Prop
  | .root f => f.value = upright o
  | .edge f b p => p.sound o ∧ det f.value p.top.value b.value ≠ 0 ∧
    dot f.value.1 f.value.1 = 1 ∧ f.value.1 + p.top.value.1 ≠ 0

def Spine.fits (k N : ℕ) : Spine → Prop
  | .root f => f.fits k N
  | .edge f b p => f.fits k N ∧ b.fits k N ∧ p.fits k N

structure Face where
  stem : Spine
  cuts : List (Seed × Seed)

def Face.panel (a : Face) : Panel :=
  ⟨a.cuts.map fun z => meet a.stem.top.value z.1.value z.2.value,
    a.stem.path, a.stem.top.value⟩
def Face.sound (a : Face) (o : V) :=
  a.stem.sound o ∧ ∀ z ∈ a.cuts, det a.stem.top.value z.1.value z.2.value ≠ 0
def Face.fits (a : Face) (k N d m : ℕ) :=
  a.stem.fits k N ∧ a.stem.path.length ≤ d ∧ a.cuts.length ≤ m ∧
  ∀ z ∈ a.cuts, z.1.fits k N ∧ z.2.fits k N

variable {k N d m : ℕ} {o : V} {f b : Seed} {p : Spine} {a : Face}

theorem routed (ok : p.sound o) :
    dot p.top.value.1 p.top.value.1 = 1 ∧ Route o p.path p.top.value := by
  induction p with
  | root s =>
    change s.value = upright o at ok
    rw [Spine.top,Spine.path,ok]
    exact ⟨by norm_num [dot,upright],.base⟩
  | edge f b p ih =>
    obtain ⟨prev,h,u,v⟩ := ok
    obtain ⟨e,t⟩ := ih prev
    obtain ⟨x,y,_⟩ := incidence h
    exact ⟨u,Route.via (h:=joint f b p) (g:=p.top.value) ⟨u,e,v⟩ rfl rfl x y t⟩

theorem valid (ok : a.sound o) : a.panel.valid o := by
  refine ⟨(routed ok.1).2,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact (incidence (ok.2 z hz)).1

theorem common (ok : det f.value p.top.value b.value ≠ 0)
    {x : V} (h : onPlane f.value x) (g : onPlane p.top.value x) (o : V) :
    place o (Spine.edge f b p).path x = place o p.path x := by
  have u := incidence ok
  exact shared_edge (h:=joint f b p) rfl rfl u.1 u.2.1 h g o p.path

def planeBits (k N : ℕ) := N^18 * (k+1)
def cornerBits (k N : ℕ) := 30 * planeBits k N + 10

theorem seed_limit (h : f.fits k N) : planeBound (planeBits k N) f.value :=
  chain_polynomial h.2.1 h.2.2 h.1

theorem spine_limit (h : p.fits k N) :
    planeBound (planeBits k N) p.top.value ∧
    ∀ j ∈ p.path, Hinge.small j (cornerBits k N) := by
  induction p with
  | root f => exact ⟨seed_limit h,by simp [Spine.path]⟩
  | edge f b p ih =>
    obtain ⟨u,v,w⟩ := h
    obtain ⟨old,t⟩ := ih w
    have h₁ := seed_limit u
    refine ⟨h₁,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · have le : planeBits k N ≤ cornerBits k N := by unfold cornerBits; omega
      exact ⟨meet_height h₁ old (seed_limit v),h₁.1.mono le,old.1.mono le⟩
    · exact t j hj

theorem panel_limit (h : a.fits k N d m) :
    a.panel.fits (cornerBits k N) d m := by
  obtain ⟨u,v,w,t⟩ := h
  obtain ⟨z,y⟩ := spine_limit u
  refine ⟨v,by simpa [Face.panel] using w,y,?_⟩
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact meet_height z (seed_limit (t q hq).1) (seed_limit (t q hq).2)

#print axioms valid
#print axioms common
#print axioms panel_limit
end SaddleMount.Develop.Surface
