import SolverRelayTravel

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
open Param Param.Address SingleCut
open scoped Classical
noncomputable section
variable {X : Type} {D : Data X} {d : Sweeps D} {a : Live D}
    {x y : SpaceAt a} {C : Task D → Prop}

def subtask (a : Live D) (x y : SpaceAt a)
    (hx : x ∈ surface a.val.query) (hy : y ∈ surface a.val.query)
    (lx : D.listed a.val.x x) (ly : D.listed a.val.x y) : Task D :=
  ⟨a.val.x,a.val.k + 1,Task.lt a.property,x,y,hx,hy,lx,ly,false,false⟩

def passage (C : Task D → Prop) (a : Live D) (x y : SpaceAt a) :=
  ∃ hx hy lx ly, C (subtask a x y hx hy lx ly)

theorem pass (ih : ∀ b : Task D, b.rank < a.val.rank → C b → accepts d b = true)
    (p : present d a x) (q : present d a y) (h : passage C a x y) : travel d a x y := by
  obtain ⟨i,hi,rfl⟩ := p
  obtain ⟨j,hj,rfl⟩ := q
  obtain ⟨l,r,u,v,good⟩ := h
  refine ⟨i,j,⟨hi,hj⟩,rfl,rfl,.single ?_⟩
  by_cases e : direct d a i j
  · exact straight _ _ e
  have live : both d a i j ∧ save d a i j := ⟨⟨hi,hj⟩,u,v⟩
  have lt := down d a i j
  rw [child,ite_eq_right e,dite_eq_left live] at lt
  rw [link,child,ite_eq_right e,dite_eq_left live]
  exact ih _ lt good

theorem cross.ports {K : Set (SpaceAt a)} {t : SpaceAt a → ℝ} {u : Track K t}
    (p : cross d a (u.port false) (u.port true)) (i j : Bool) : Relay.travel d a (u.port i) (u.port j) := by
  have l := p.travel
  cases i <;> cases j
  · exact l.left.cross.travel
  · exact l
  · exact p.reverse.travel
  · exact l.right.cross.travel

theorem chain {K : Set (SpaceAt a)} {t : SpaceAt a → ℝ}
    {J : Type} {f : J → Track K t} {i j : J}
    (ih : ∀ b : Task D, b.rank < a.val.rank → C b → accepts d b = true)
    (sections : ∀ i, cross d a ((f i).port false) ((f i).port true))
    (meet : ∀ i j u v, (f i).edge u = (f j).edge v →
      (f j).port v ∈ connectedComponentIn (fiber K t ((f i).edge u)) ((f i).port u) →
      passage C a ((f i).port u) ((f j).port v))
    (path : Reach (fun i j => Track.Meet (f i) (f j)) i j) :
    ∀ u v, travel d a ((f i).port u) ((f j).port v) := by
  induction path with
  | refl i => exact (sections i).ports (u:=f i)
  | @step i k j e _ tail =>
    obtain ⟨b,c,eq,m⟩ := e
    intro u v
    have first := (sections i).ports (u:=f i) u b
    have last := tail c v
    exact first.trans ((pass ih first.right last.left (meet i k b c eq m)).trans last)

#print axioms chain
end
end Bridge.Workspace.Relay
