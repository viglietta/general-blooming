import SolverFanValenceBasic

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

open Book.Jacket Book.Jacket.Casing Book.Clear.Order.Layout
open Blade.Joint (Corner)
open Fill (hubs rays)
variable {n : ℕ}

structure Panel (α γ : Type) where
  Zone : Set α
  Entry : Type
  ids : Entry → Set α
  label : Entry → γ
  inside : ∀ i, ids i ⊆ Zone
  pair : Clean ids

namespace Panel
variable {γ : Type}

def has (P : Panel α γ) (x y : α) (i : γ) :=
  ∃ j, hits P.ids x y j ∧ P.label j = i

def single (P : Panel α γ) (x y : α) : Prop :=
  ∀ i j, P.has x y i → P.has x y j → i = j

theorem inside_pair {P : Panel α γ} {x y : α} {i : γ} (h : P.has x y i) :
    x ∈ P.Zone ∧ y ∈ P.Zone := by
  obtain ⟨j,p,_⟩ := h
  exact ⟨P.inside j p.1,P.inside j p.2⟩

theorem two (P : Panel α γ) {x y : α} (l : x ≠ y) : Two (P.has x y) :=
  (P.pair x y l).transfer P.label (fun _ h => h)

def emit (s : κ → Fin (n+1)) : ι ⊕ κ → ι ⊕ Fin (n+1)
  | .inl i => .inl i
  | .inr j => .inr (s j)

theorem emit_inj {s : κ → Fin (n+1)} (e : Function.Injective s) :
    Function.Injective (emit (ι:=ι) s) := by
  rintro (i|i) (j|j) v <;> simp [emit,e.eq_iff] at v ⊢
  all_goals assumption

variable {D : Fill.Mesh ι n} {f : Fin (n+1) → α} {b : κ → Fin (n+1)}
    (a : Function.Injective f) (c : Clean (polygon D)) (d : Function.Injective b)
    (m : ι ⊕ κ → γ)

def build (a : Function.Injective f) (c : Clean (polygon D)) (d : Function.Injective b)
    (m : ι ⊕ κ → γ) : Panel α γ where
  Zone := range f
  Entry := ι ⊕ κ
  ids i := f '' polygon D (emit b i)
  label := m
  inside _ := image_subset_range _ _
  pair := by
    rintro x y e i j k ⟨⟨u,p,rfl⟩,⟨v,q,rfl⟩⟩ ⟨⟨u',r,h⟩,⟨v',s,l⟩⟩
      ⟨⟨u'',t,o⟩,⟨v'',w,z⟩⟩
    have k1 := a h
    have k2 := a l
    have k3 := a o
    have k4 := a z
    subst u' v' u'' v''
    have inj : Function.Injective (emit (ι:=ι) b) := emit_inj d
    exact (c u v (fun x => e (congrArg f x)) _ _ _ ⟨p,q⟩ ⟨r,s⟩ ⟨t,w⟩).imp
      (fun u => inj u) (Or.imp (fun u => inj u) (fun u => inj u))

theorem hidden {x y : α} {r : Fin (n+1)} (w : r ∉ range b) (e : x ≠ y)
    (u : x ∈ range (f ∘ endpoint r)) (v : y ∈ range (f ∘ endpoint r)) :
    (build a c d m).single x y := by
  obtain ⟨g,rfl⟩ := u
  obtain ⟨k,rfl⟩ := v
  have ne : endpoint r g ≠ endpoint r k := fun w => e (congrArg f w)
  have pr {j} (t : hits (build a c d m).ids (f (endpoint r g)) (f (endpoint r k)) j) :
      hits (polygon D) (endpoint r g) (endpoint r k) (emit b j) := by
    obtain ⟨⟨i,p,h⟩,⟨l,q,z⟩⟩ := t
    have i' := a h
    have l' := a z
    subst i l
    exact ⟨p,q⟩
  have miss (t : ι ⊕ κ) : Sum.inr r ≠ emit b t := by
    rintro h
    cases t with
    | inl _ => cases h
    | inr t => exact w ⟨t,(Sum.inr.inj h).symm⟩
  rintro _ _ ⟨i,h,rfl⟩ ⟨j,q,rfl⟩
  have l : hits (polygon D) (endpoint r g) (endpoint r k) (.inr r) :=
    ⟨⟨g,rfl⟩,⟨k,rfl⟩⟩
  rcases c _ _ ne _ _ _ (pr h) (pr q) l with a|a|a
  · exact congrArg m (emit_inj d a)
  · exact (miss i a).elim
  exact (miss j a).elim

#print axioms hidden
end Panel
end TriangleTree.Growth.Valence
