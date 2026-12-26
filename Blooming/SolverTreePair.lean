import SolverTreeFrame
import SolverTreeJacket

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

variable {α β : Type} {s t : Set α} {f : α → β}

theorem edge.symm (e : edge s t) : edge t s := by
  obtain ⟨x,y,z,a,b⟩ := e
  exact ⟨x,y,z,⟨a.2,a.1⟩,b.2,b.1⟩

theorem edge.map (e : edge s t) (p : Function.Injective f) : edge (f '' s) (f '' t) := by
  obtain ⟨x,y,z,a,b⟩ := e
  exact ⟨f x,f y,p.ne z,⟨⟨x,a.1,rfl⟩,x,a.2,rfl⟩,⟨y,b.1,rfl⟩,y,b.2,rfl⟩

theorem triangle.map (e : triangle s) (p : Function.Injective f) : triangle (f '' s) := by
  obtain ⟨x,y,z,a,b,c,rfl⟩ := e
  exact ⟨f x,f y,f z,p.ne a,p.ne b,p.ne c,by simp⟩

namespace Rim
variable {ι κ : Type}

abbrev Label (α κ : Type) := (Bool × α) ⊕ (κ × Bool)

def name (b : Bool) (v : α) : Label α κ := .inl (b,v)
def extra (k : κ) (b : Bool) : Label α κ := .inr (k,b)

theorem faithful (b : Bool) : Function.Injective (name (α:=α) (κ:=κ) b) :=
  fun _ _ e => congrArg Prod.snd (Sum.inl.inj e)

def pair (u v : Bool → α) : Fin 2 → Set α
  | 0 => {u false,u true,v true}
  | 1 => {u false,v true,v false}

theorem pair_tri {u v : Bool → α} (a : Function.Injective u) (b : Function.Injective v)
    (e : ∀ x y, u x ≠ v y) (i : Fin 2) : triangle (pair u v i) := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl
  · exact ⟨_,_,_,a.ne Bool.false_ne_true,e false true,e true true,rfl⟩
  exact ⟨_,_,_,e false true,e false false,b.ne (Ne.symm Bool.false_ne_true),rfl⟩

theorem across {u v : Bool → α} (e : u false ≠ v true) :
    edge (pair u v 1) (pair u v 0) :=
  ⟨_,_,e,⟨.inl rfl,.inl rfl⟩,.inr (.inl rfl),.inr (.inr rfl)⟩

theorem base {u v : Bool → α} (a : Function.Injective u)
    (g : ∀ b, u b ∈ s) : edge (pair u v 0) s :=
  ⟨_,_,a.ne Bool.false_ne_true,⟨.inl rfl,g false⟩,.inr (.inl rfl),g true⟩

theorem far {u v : Bool → α} (a : Function.Injective v)
    (g : ∀ b, v b ∈ s) : edge s (pair u v 1) :=
  ⟨_,_,a.ne Bool.false_ne_true,⟨g false,.inr (.inr rfl)⟩,g true,.inr (.inl rfl)⟩

#print axioms pair_tri
#print axioms across
end Rim
end
end TriangleTree.Growth
