import DividerMotionValence

noncomputable section
namespace SaddleShell.DividerMotion.Plate
open Set
open scoped Classical
variable {μ t : ℝ} {A : Plate μ t} {P : Point} {l : A.Face}

theorem Mark.unique {p q : A.Mark} (hp : p.on l) (hq : q.on l)
    (e : p.openAt 1 = q.openAt 1) : p = q := by
  rw [p.start,q.start] at e
  have h := A.physical_inj e
  have hm := (same_label hp hq).1
  cases p
  cases q
  congr

def Face.eval {β : Type*} [Zero β] (l : A.Face) (f : A.Mark → β) (P : Point) : β :=
  if h : P ∈ l.polygon then f ((l.mem.mp h).choose) else 0

theorem Face.eval_at {β : Type*} [Zero β] {p : A.Mark} (hp : p.on l)
    (f : A.Mark → β) : l.eval f (p.openAt 1) = f p := by
  have h : p.openAt 1 ∈ l.polygon := l.mem.mpr ⟨p,hp,rfl⟩
  rw [eval,dite_eq_left h]
  exact congrArg f (Mark.unique (l.mem.mp h).choose_spec.1 hp (l.mem.mp h).choose_spec.2)

end SaddleShell.DividerMotion.Plate

namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion Set
open scoped Classical
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)
  {d e : X.layout.Face} {P Q : Point} {i j : Panel q B}
  {l : (T.plate i).Face} {k : (T.plate j).Face}
  {p : (T.plate i).Mark} {w : (T.plate j).Mark}

def openPt (d : X.layout.Face) : Point → Point :=
  (X.unpack d).2.eval (fun p => p.openAt 0)
def net (d : X.layout.Face) : Point → Point :=
  (X.unpack d).2.eval (fun p => X.dock.net p)
def move (d : X.layout.Face) (P : Point) : ℝ → Point :=
  (X.unpack d).2.eval (fun p => X.dock.bloom p) P

theorem read_open (hp : p.on l) : X.openPt (X.name i l) (p.openAt 1) = p.openAt 0 := by
  cases l <;> exact Plate.Face.eval_at hp (fun x => x.openAt 0)

theorem read_net (hp : p.on l) : X.net (X.name i l) (p.openAt 1) = X.dock.net p := by
  cases l <;> exact Plate.Face.eval_at hp (fun x => X.dock.net x)

theorem read_move (hp : p.on l) : X.move (X.name i l) (p.openAt 1) = X.dock.bloom p := by
  cases l <;> exact Plate.Face.eval_at hp (fun x => X.dock.bloom x)

theorem base_open (r : Bool) (i : Panel q B)
    (hp : P ∈ X.polygon (X.layout.base r i)) :
    X.openPt (X.layout.base r i) P = P := by
  rw [X.polygon_base] at hp
  obtain ⟨x,hx,rfl⟩ := ((T.plate i).base r).mem.mp hp
  have e : X.name i ((T.plate i).base r) = X.layout.base r i := by cases r <;> rfl
  rw [← e,X.read_open hx]
  exact x.stationary (.inl (by cases r <;> exact hx.1)) 0

theorem free_open (k : Edges T) (hp : P ∈ X.polygon (X.layout.strip k))
    (hq : P ∈ X.polygon (X.layout.base false k.1)) :
    X.openPt (X.layout.strip k) P = P := by
  rcases k with ⟨i,k,hk⟩
  let l := Plate.Face.strip (A := T.plate i) k hk
  obtain ⟨x,hx,rfl⟩ := l.mem.mp hp
  obtain ⟨Y,hY,e⟩ := hq
  have h := (T.plate i).physical_inj (e.trans x.start)
  have h0 : Y.2.2 = 0 := hY.2
  exact (X.read_open hx).trans (x.stationary (.inr (h ▸ h0)) 0)

theorem fixed_open (hp : P ∈ X.polygon X.layout.farEnd) :
    X.openPt X.layout.farEnd P = P := by
  let l := Plate.Face.strip (A := T.plate T.hub) X.dock.edge X.dock.positive
  have eq : X.layout.farEnd = X.name T.hub l := by simp [Layout.farEnd,layout,l,name]
  rw [eq] at hp ⊢
  rw [X.polygon_name] at hp
  obtain ⟨x,hx,rfl⟩ := l.mem.mp hp
  have hm := (hx.2.resolve_right (fun e => e.1 X.dock.fixed)).2
  exact (X.read_open hx).trans (x.stationary (.inl hm) 0)

theorem held (h : X.layout.Keeps d e) (hp : P ∈ X.polygon d) (hq : P ∈ X.polygon e) :
    X.openPt d P = X.openPt e P := by
  cases h with
  | first r side i hi => exact (X.base_open r _ hp).trans (X.base_open r _ hq).symm
  | next r side i j hij => exact (X.base_open r _ hp).trans (X.base_open r _ hq).symm
  | attach r c => exact (X.base_open r _ hp).trans (X.base_open r _ hq).symm
  | rim k => exact (X.free_open k hp hq).trans (X.base_open false _ hq).symm
  | diagonal k => exact (Bool.false_ne_true k.property).elim
  | bridge => exact (X.base_open true _ hp).trans (X.fixed_open hq).symm

theorem along (h : X.labels.linked P d e) :
    X.openPt d P = X.openPt e P := by
  induction h with
  | refl => rfl
  | tail _ hk ih =>
    have a := (X.contains P _).mpr hk.2.1
    have b := (X.contains P _).mpr hk.2.2
    rcases hk.1 with he|he
    · exact ih.trans (X.held he a b)
    · exact ih.trans (X.held he b a).symm

theorem net_exact (h0 : T.Safe 0) (h1 : T.Safe 1)
    (hp : P ∈ X.polygon d) (hq : Q ∈ X.polygon e) :
    X.net d P = X.net e Q ↔ P = Q ∧ X.labels.linked P d e := by
  obtain ⟨i,l,x,hd,hx,rfl⟩ := (X.contains P d).mp hp
  obtain ⟨j,k,y,he,hy,rfl⟩ := (X.contains Q e).mp hq
  change X.name i l = d at hd
  change X.name j k = e at he
  subst d e
  rw [X.read_net hx,X.read_net hy]
  refine ⟨X.labels.net X.dock h0 h1 hx hy,?_⟩
  rintro ⟨eq,h⟩
  have a := X.along h
  rw [X.read_open hx] at a
  rw [eq,X.read_open hy] at a
  exact (X.dock.net_exact h0 h1 x y).2.1.mpr a

#print axioms net_exact
end FreeNet.Distributed.DividerTree.Slabs.Actual
