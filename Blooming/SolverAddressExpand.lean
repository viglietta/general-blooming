import SolverAddressSearch

namespace Bridge.Workspace.Param.Address
open Complexity SingleCut FiniteDrawing.FiniteZero Sweep
open SourceSpace (Bits)
noncomputable section

variable {m : ℕ}

def tip (a : Bits m) (b : Bool) : Bits (m+1) :=
  ⟨b :: a.val,by rw [List.length_cons,a.property]⟩

def body (a : Bits (m+1)) : Bits m :=
  ⟨a.val.tail,by rw [List.length_tail,a.property,Nat.add_sub_cancel]⟩

def side (a : Bits (m+1)) := a.val.headD false

@[simp] theorem body_tip (a : Bits m) (b : Bool) : body (tip a b) = a := rfl
@[simp] theorem side_tip (a : Bits m) (b : Bool) : side (tip a b) = b := rfl

def expand (p : Bits m → Bits m → Bool → Bool → Prop) (a b : Bits (m+1)) :=
  body a = body b ∨ p (body a) (body b) (side a) (side b)

theorem expand_reach (p : Bits m → Bits m → Bool → Bool → Prop) (i j : Bits m) :
    Reach (expand p) (tip i false) (tip j false) ↔
      Reach (fun u v => ∃ a b, p u v a b) i j := by
  constructor
  · have collapse (u v : Bits (m+1)) (h : Reach (expand p) u v) :
        Reach (fun i j => ∃ a b, p i j a b) (body u) (body v) := by
      induction h with
      | refl => exact .refl _
      | step e _ ih =>
        rcases e with eq | edge
        · rw [eq]; exact ih
        · exact .step ⟨_,_,edge⟩ ih
    exact collapse _ _
  · intro h
    induction h with
    | refl => exact .refl _
    | @step x y z e _ ih =>
      obtain ⟨a,b,edge⟩ := e
      have l : expand p (tip x false) (tip x a) := Or.inl rfl
      have c : expand p (tip x a) (tip y b) := Or.inr edge
      have r : expand p (tip y b) (tip y false) := Or.inl rfl
      exact .step l (.step c (.step r ih))

variable {r : Query} (d : SweepData r)

def selectedLink (u v : Bits d.w) (a b : Bool) :=
  usable d (Controller.value u.val) ∧ usable d (Controller.value v.val) ∧
    Link (r:=r) (trace d (Controller.value u.val)) (trace d (Controller.value v.val)) a b

theorem split_iff (u v : Bits d.w) :
    d.adjacent u v ↔ ∃ a b, selectedLink d u v a b := by
  rw [adjacent_iff]
  constructor
  · rintro ⟨l,r',a,b,e,c⟩
    exact ⟨a,b,l,r',e,c⟩
  · rintro ⟨a,b,l,r',e,c⟩
    exact ⟨l,r',a,b,e,c⟩

theorem expanded :
    r.path ↔ Reach (expand (selectedLink d)) (tip d.source false) (tip d.target false) := by
  have e : d.adjacent = (fun u v => ∃ a b, selectedLink d u v a b) :=
    funext fun u => funext fun v => propext (split_iff d u v)
  rw [d.search,expand_reach,e]

#print axioms expanded
end
end Bridge.Workspace.Param.Address
