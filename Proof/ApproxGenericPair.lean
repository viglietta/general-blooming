import ApproxGeneric

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open EffectivePlane TriangleTree.Deform

namespace Tagged

variable {α β : Type}

def left : α → Bool ⊕ α ⊕ β := fun x => .inr (.inl x)
def right : β → Bool ⊕ α ⊕ β := fun x => .inr (.inr x)

theorem combine (x y : R) (f : α → R) (g : β → R) (l : Tagged α) (r : Tagged β)
    (hl : l.proper) (hr : r.proper) :
    ∃ (h : Bool ⊕ α ⊕ β → R) (t : Tagged (Bool ⊕ α ⊕ β)), t.proper ∧
      t.read h = Pattern.split x y (l.read f) (r.read g) := by
  let h : Bool ⊕ α ⊕ β → R := Sum.elim (fun i => if i then y else x) (Sum.elim f g)
  have pl : Function.Injective (left (α:=α) (β:=β)) := by
    intro a b e
    simpa only [left,Sum.inr.injEq,Sum.inl.injEq] using e
  have pr : Function.Injective (right (α:=α) (β:=β)) := by
    intro a b e
    simpa only [right,Sum.inr.injEq] using e
  refine ⟨h,.fork (.inl false) (.inl true) (l.rename left) (r.rename right),?_,?_⟩
  · exact ⟨by simp,free_rename _ _ _ (by simp [left]),free_rename _ _ _ (by simp [left]),
      free_rename _ _ _ (by simp [right]),free_rename _ _ _ (by simp [right]),
      proper_rename pl hl,proper_rename pr hr⟩
  · rw [read,read_rename,read_rename]
    rfl

theorem labels (T : Pattern) :
    ∃ α : Type, Nonempty (Fintype α) ∧ ∃ (f : α → R) (t : Tagged α), t.proper ∧ t.read f = T := by
  induction T with
  | endBranch => exact ⟨Empty,⟨inferInstance⟩,Empty.elim,.tip,trivial,rfl⟩
  | split x y l r L R =>
    obtain ⟨α,⟨ia⟩,f,p,a,rfl⟩ := L
    obtain ⟨β,⟨ib⟩,g,q,b,rfl⟩ := R
    exact ⟨Bool ⊕ α ⊕ β,⟨inferInstance⟩,combine x y f g p q a b⟩

abbrev Ground (α β : Type) := (Bool × Bool) ⊕ α ⊕ β

def initial (q : Quad) : Bool × Bool → R
  | (false,false) => q.a
  | (false,true) => q.b
  | (true,false) => q.c
  | (true,true) => q.d

set_option maxHeartbeats 450000 in
theorem regular_pair [Fintype α] [Fintype β] (q : Quad)
    (f : α → R) (g : β → R) {l : Tagged α} {r : Tagged β} (hl : l.proper) (hr : r.proper)
    {ε : ℝ} (e : 0 < ε) :
    ∃ (q' : Quad) (L R' : Pattern), q'.within ε q ∧ L.within ε (l.read f) ∧
      R'.within ε (r.read g) ∧ L.regular q' ∧ R'.regular q' := by
  let a : Ground α β := .inl (false,false)
  let b : Ground α β := .inl (false,true)
  let c : Ground α β := .inl (true,false)
  let d : Ground α β := .inl (true,true)
  let u : α → Ground α β := fun i => .inr (.inl i)
  let v : β → Ground α β := fun i => .inr (.inr i)
  let s : Ground α β → R := Sum.elim (initial q) (Sum.elim f g)
  have hd : Four.distinct (a,b,c,d) := by simp [Four.distinct,a,b,c,d]
  have pu : Function.Injective u := by
    intro i j h
    simpa only [u,Sum.inr.injEq,Sum.inl.injEq] using h
  have pv : Function.Injective v := by
    intro i j h
    simpa only [v,Sum.inr.injEq] using h
  obtain ⟨t,_,close,all⟩ := simultaneous s e
  obtain ⟨rl,cl⟩ := all (l.rename u) a b c d (proper_rename pu hl) hd
    (free_rename _ _ _ (by simp [u,a])) (free_rename _ _ _ (by simp [u,b]))
    (free_rename _ _ _ (by simp [u,c])) (free_rename _ _ _ (by simp [u,d]))
  obtain ⟨rr,cr⟩ := all (r.rename v) a b c d (proper_rename pv hr) hd
    (free_rename _ _ _ (by simp [v,a])) (free_rename _ _ _ (by simp [v,b]))
    (free_rename _ _ _ (by simp [v,c])) (free_rename _ _ _ (by simp [v,d]))
  rw [read_rename l u s] at cl
  rw [read_rename r v s] at cr
  exact ⟨quad t a b c d,(l.rename u).read t,(r.rename v).read t,
    ⟨close a,close b,close c,close d⟩,cl,cr,rl,rr⟩

end Tagged

theorem regular_pair (q : Quad) (T U : Pattern) {ε : ℝ} (e : 0 < ε) :
    ∃ (q' : Quad) (T' U' : Pattern), q'.within ε q ∧ T'.within ε T ∧
      U'.within ε U ∧ T'.regular q' ∧ U'.regular q' := by
  obtain ⟨α,⟨ia⟩,f,l,p,rfl⟩ := Tagged.labels T
  obtain ⟨β,⟨ib⟩,g,r,s,rfl⟩ := Tagged.labels U
  exact Tagged.regular_pair q f g p s e

theorem regular_template (q : Quad) (T : Pattern) {ε : ℝ} (e : 0 < ε) :
    ∃ (q' : Quad) (T' : Pattern), q'.within ε q ∧ T'.within ε T ∧ T'.regular q' := by
  obtain ⟨q',T',_,a,b,_,p,_⟩ := regular_pair q T .endBranch e
  exact ⟨q',T',a,b,p⟩

#print axioms regular_pair
#print axioms regular_template

end SaddleMount.TrianglePair.Approx
end
