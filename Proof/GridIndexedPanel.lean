import GridIndexedBoundary

namespace SaddleMount.TrianglePair.Wing.Zig
open ExplicitNormal EffectivePlane Approx Approx.Quant Approx.Grid TriangleTree.Deform
variable {α : Type} {k K : ℕ} {g H : α → V} {s : Boundary} {w : Window α} {ws : List (Window α)}

structure Panel (α : Type) where
  window : Window α
  before : Boundary
  off : Boundary
  along : Boundary

def initial (g : α → V) (K : ℕ) (s : Boundary) (w : Window α) : Panel α :=
  ⟨w,s,w.headBranch g K s,w.launch g K s⟩

def ordinary (g : α → V) (K : ℕ) (s : Boundary) (w : Window α) : Panel α :=
  ⟨w,s,w.branch g K s,w.exit g K s⟩

def rest (g : α → V) (K : ℕ) (s : Boundary) : List (Window α) → List (Panel α)
  | [] => []
  | w::ws => ordinary g K s w :: rest g K (w.exit g K s) ws

def batch (g : α → V) (K : ℕ) (s : Boundary) : List (Window α) → List (Panel α)
  | [] => []
  | w::ws => initial g K s w :: rest g K (w.launch g K s) ws

namespace Panel
variable {t : Panel α}

def points (t : Panel α) := [(t.window.x,t.along.a),(t.window.y,t.along.c)]
def top (t : Panel α) : Triangle α :=
  ⟨(t.window.a,t.before.a),(t.window.b,t.before.b),(t.window.x,t.along.a),t.off.ab⟩
def bottom (t : Panel α) : Triangle α :=
  ⟨(t.window.d,t.before.c),(t.window.f,t.before.d),(t.window.y,t.along.c),t.off.cd⟩
def faces (t : Panel α) := [t.top,t.bottom]

structure Good (g : α → V) (k : ℕ) (t : Panel α) : Prop where
  front : Face t.before.a t.before.b t.along.a t.off.ab
  rear : Face t.before.c t.before.d t.along.c t.off.cd
  branch : Acc k t.off (Tagged.quad (lift ∘ g) t.window.b t.window.x t.window.f t.window.y)
  next : Acc k t.along (Tagged.quad (lift ∘ g) t.window.x t.window.a t.window.y t.window.d)
  step : t.along.b = t.before.a ∧ t.along.d = t.before.c
  arm : t.off.a = t.before.b ∧ t.off.b = t.along.a ∧ t.off.c = t.before.d ∧ t.off.d = t.along.c

structure Installed (H : α → V) (t : Panel α) : Prop where
  front : t.top.Valid H
  rear : t.bottom.Valid H
  side : Placed t.off t.window.b t.window.x t.window.f t.window.y H
  next : Placed t.along t.window.x t.window.a t.window.y t.window.d H

theorem install (v : Good g k t)
    (a : Placed t.before t.window.a t.window.b t.window.d t.window.f H)
    (q : ∀ p ∈ t.points, p.2 = H p.1) : Installed H t := by
  obtain ⟨aa,bb,dd,ff⟩ := a
  obtain ⟨b,x,f,y⟩ := v.arm
  have px : t.along.a = H t.window.x := q _ (List.mem_cons_self ..)
  have py : t.along.c = H t.window.y := q _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨⟨aa,bb,px,v.front⟩,⟨dd,ff,py,v.rear⟩,⟨b.trans bb,x.trans px,f.trans ff,y.trans py⟩,
    ⟨px,v.step.1.trans aa,py,v.step.2.trans dd⟩⟩

end Panel

theorem good_rest (u : Finished g K k s ws) : ∀ t ∈ rest g K s ws, t.Good g k := by
  induction ws generalizing s with
  | nil => simp [rest]
  | cons w ws ih =>
    rw [Finished] at u
    intro t h
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨u.1.front,u.1.rear,u.1.off,u.1.along,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    exact ih u.2 t m

theorem good (u : Launched g K k s ws) : ∀ t ∈ batch g K s ws, t.Good g k := by
  cases ws with
  | nil => simp [batch]
  | cons w ws =>
    rw [Launched] at u
    intro t h
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨u.1.front,u.1.rear,u.1.off,u.1.along,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    exact good_rest u.2 t m

def Start (s : Boundary) (H : α → V) (ws : List (Window α)) :=
  ∀ w t, ws = w::t → Placed s w.a w.b w.d w.f H

theorem follow {t : Panel α} (i : t.Installed H) (z : ∀ w u, ws = w::u → t.window.leads w) :
    Start t.along H ws := by
  intro v u e
  obtain ⟨a,b,_,d,f,_⟩ := z v u e
  rw [a,b,d,f]
  exact i.next

theorem install_rest (u : Finished g K k s ws) (a : Start s H ws) (j : Indexed ws)
    (q : ∀ p ∈ (rest g K s ws).flatMap Panel.points, p.2 = H p.1) :
    ∀ t ∈ rest g K s ws, t.Installed H := by
  induction ws generalizing s with
  | nil => simp [rest]
  | cons w ws ih =>
    have b := good_rest u (ordinary g K s w) (List.mem_cons_self ..)
    rw [rest,List.flatMap_cons] at q
    have z := Panel.install b (a w ws rfl) (fun p h => q p (List.mem_append_left _ h))
    obtain ⟨_,y,m⟩ := j
    rw [Finished] at u
    intro t h
    rcases List.mem_cons.mp h with rfl|v
    · exact z
    exact ih u.2 (follow z y) m (fun p e => q p (List.mem_append_right _ e)) t v

theorem install (u : Launched g K k s ws) (a : Start s H ws) (j : Indexed ws)
    (q : ∀ p ∈ (batch g K s ws).flatMap Panel.points, p.2 = H p.1) :
    ∀ t ∈ batch g K s ws, t.Installed H := by
  cases ws with
  | nil => simp [batch]
  | cons w ws =>
    have b := good u (initial g K s w) (List.mem_cons_self ..)
    rw [batch,List.flatMap_cons] at q
    have z := Panel.install b (a w ws rfl) (fun p h => q p (List.mem_append_left _ h))
    obtain ⟨_,y,m⟩ := j
    rw [Launched] at u
    intro t h
    rcases List.mem_cons.mp h with rfl|v
    · exact z
    exact install_rest u.2 (follow z y) m (fun p e => q p (List.mem_append_right _ e)) t v

#print axioms install
end SaddleMount.TrianglePair.Wing.Zig
