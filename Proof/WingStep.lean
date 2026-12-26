import WingBudget

namespace SaddleMount.TrianglePair.Wing
open ExplicitNormal EffectivePlane Approx Approx.Quant Approx.Grid TriangleTree.Deform

variable {α : Type} {e B p k K : ℕ} {g : α → V} {f : α → R}
  {a b c d x y l i : α}

def Window.Proper (w : Window α) :=
  Four.distinct (w.x,w.a,w.b,w.c) ∧ Four.distinct (w.y,w.d,w.f,w.l) ∧
  Four.distinct (w.y,w.d,w.f,w.x)

def Window.edge (w : Window α) (g : α → V) (s : Boundary) (K : ℕ) :=
  Seed s.a s.b (unit (g w.a) (g w.b) (g w.x) K) ∧
  Seed s.c s.d (unit (g w.d) (g w.f) (g w.y) K)

def Window.starting (w : Window α) (g : α → V) := Tagged.quad (lift ∘ g) w.a w.b w.d w.f

def Window.exit (w : Window α) (g : α → V) (K : ℕ) (s : Boundary) : Boundary :=
  let v := shoot (s.a,s.c) (shot g K w)
  ⟨v.1,s.a,v.2,s.c,unit (g w.x) (g w.a) (g w.c) K,
    unit (g w.f) (g w.x) (g w.y) K,s.ac,unit (g w.y) (g w.d) (g w.l) K⟩

def Window.branch (w : Window α) (g : α → V) (K : ℕ) (s : Boundary) : Boundary :=
  let v := w.exit g K s
  ⟨s.b,v.a,s.d,v.c,unit (g w.a) (g w.b) (g w.x) K,s.bd,
    v.ac,unit (g w.d) (g w.f) (g w.y) K⟩

structure Completed (w : Window α) (g : α → V) (K k : ℕ) (s : Boundary) : Prop where
  front : Face s.a s.b (w.exit g K s).a (unit (g w.a) (g w.b) (g w.x) K)
  rear : Face s.c s.d (w.exit g K s).c (unit (g w.d) (g w.f) (g w.y) K)
  off : Acc k (w.branch g K s) (Tagged.quad (lift ∘ g) w.b w.x w.f w.y)
  along : Acc k (w.exit g K s) (Tagged.quad (lift ∘ g) w.x w.a w.y w.d)

def rate (B p : ℕ) := loss B p + loss B p

theorem completes (z : Robust e B p f g) {w : Window α} (h : w.Proper) {s : Boundary}
    (a : Acc (k+rate B p) s (w.starting g)) (pin : w.edge g s K)
    (b : k+rate B p ≤ K) : Completed w g K k s := by
  have a₁ := a.lower (k:=k+loss B p+loss B p) (by unfold rate; omega)
  have a₂ := a.lower (k:=k+loss B p) (by unfold rate; omega)
  have a₃ := a.lower (k:=k) (by omega)
  have e₀ : err (lift (g w.c)) (lift (g w.c)) ≤ EffectivePlane.step (k+loss B p+loss B p)^2 := by
    simp [err,len,inner]; positivity
  obtain ⟨xf,uf,vf,_⟩ := advance_close (k:=k+loss B p) (K:=K) z h.1 h.1
    a₁.1 e₀ (by unfold rate at b; omega)
  obtain ⟨yr,ur,vr,tie⟩ := advance_close (k:=k) (K:=K) z h.2.1 h.2.2
    a₂.2.2.1 xf (by unfold rate at b; omega)
  have l : Face s.a s.b (w.exit g K s).a (unit (g w.a) (g w.b) (g w.x) K) := ⟨pin.1,uf⟩
  have r : Face s.c s.d (w.exit g K s).c (unit (g w.d) (g w.f) (g w.y) K) := ⟨pin.2,ur⟩
  have x := xf.trans (step2_down (show k ≤ k+loss B p by omega))
  have val := a₃.2.2.2.2
  exact ⟨l,r,⟨a₃.2.1,x,a₃.2.2.2.1,yr,⟨l.last,val.right,tie,r.last⟩⟩,
    ⟨x,a₃.1,yr,a₃.2.2.1,⟨⟨vf.1,vf.2.symm⟩,tie,val.left,⟨vr.1,vr.2.symm⟩⟩⟩⟩

#print axioms completes
end SaddleMount.TrianglePair.Wing
