import QuantCompact
import SnapAssembly
import TrailTime

namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane

structure Site (α : Type) where
  a : α
  b : α
  c : α
  d : α
  x : α
  y : α

structure Address (α : Type) where
  path : List (Site α × Bool)
  site : Site α
  capA : Bool
  capB : Bool

structure Row (α : Type) where
  site : Site α
  capA : Bool
  capB : Bool
  frame : Boundary
  f : Triple
  g : Triple

structure Triangle (α : Type) where
  a : α × V
  b : α × V
  c : α × V
  n : V

variable {α : Type}

def Site.request (g : α → V) (k : ℕ) (t : Site α) :=
  proposal (g t.a) (g t.b) (g t.c) (g t.d) (g t.x) (g t.y) k

def commands (g : α → V) (k : ℕ) (l : List (Site α × Bool)) :=
  l.map (fun z => (z.1.request g k,z.2))

def evaluate (g : α → V) (k : ℕ) (s : Boundary) (z : Address α) : Row α :=
  let t := trail s (commands g k z.path)
  let u := z.site.request g k
  ⟨z.site,z.capA,z.capB,t,front t u,back t u⟩

def Row.points (z : Row α) : List (α × V) :=
  [(z.site.x,z.f.point),(z.site.y,z.g.point)]

def Row.center (z : Row α) : List (Triangle α) :=
  [⟨(z.site.a,z.frame.a),(z.site.b,z.frame.b),(z.site.x,z.f.point),z.f.base.1⟩,
   ⟨(z.site.c,z.frame.c),(z.site.d,z.frame.d),(z.site.y,z.g.point),z.g.base.1⟩]

def Row.left (z : Row α) : List (Triangle α) :=
  [⟨(z.site.a,z.frame.a),(z.site.c,z.frame.c),(z.site.x,z.f.point),z.f.left.1⟩,
   ⟨(z.site.c,z.frame.c),(z.site.x,z.f.point),(z.site.y,z.g.point),z.g.left.1⟩]

def Row.right (z : Row α) : List (Triangle α) :=
  [⟨(z.site.b,z.frame.b),(z.site.d,z.frame.d),(z.site.x,z.f.point),z.f.right.1⟩,
   ⟨(z.site.d,z.frame.d),(z.site.x,z.f.point),(z.site.y,z.g.point),z.g.right.1⟩]

def Row.faces (z : Row α) : List (Triangle α) :=
  z.center ++ (if z.capA then z.left else []) ++ (if z.capB then z.right else [])

def Triangle.Valid (h : α → V) (j : Triangle α) :=
  j.a.2 = h j.a.1 ∧ j.b.2 = h j.b.1 ∧ j.c.2 = h j.c.1 ∧ Face j.a.2 j.b.2 j.c.2 j.n

def ends : Tagged α → Bool
  | .tip => true
  | .fork _ _ _ _ => false

def prepend (t : Site α) (b : Bool) (p : Address α) : Address α :=
  {p with path := (t,b)::p.path}

def routes : Tagged α → α → α → α → α → List (Address α)
  | .tip, _, _, _, _ => []
  | .fork x y l r, a, b, c, d =>
    let t : Site α := ⟨a,b,c,d,x,y⟩
    ⟨[],t,ends l,ends r⟩ ::
      ((routes l a x c y).map (prepend t true) ++ (routes r b x d y).map (prepend t false))

variable {a b c d : α} {s : Boundary} {g h : α → V} {k : ℕ} {t : Tagged α}

theorem prepend_true (g : α → V) (k : ℕ) (s : Boundary) (u : Site α) (z : Address α) :
    evaluate g k s (prepend u true z) = evaluate g k (childA s (u.request g k)) z := rfl

theorem prepend_false (g : α → V) (k : ℕ) (s : Boundary) (u : Site α) (z : Address α) :
    evaluate g k s (prepend u false z) = evaluate g k (childB s (u.request g k)) z := rfl

theorem route_short (f : α → R) (t : Tagged α) (a b c d : α) :
    ∀ z ∈ routes t a b c d, z.path.length + 1 ≤ depth (t.read f) := by
  induction t generalizing a b c d with
  | tip => simp [routes]
  | fork x y l r L R =>
    intro z hz
    simp only [routes,List.mem_cons,List.mem_append,List.mem_map] at hz
    simp only [Tagged.read,depth]
    rcases hz with rfl | ⟨i,u,rfl⟩ | ⟨i,u,rfl⟩
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · simp only [prepend,List.length_cons]
      have := L a x c y i u
      omega
    · simp only [prepend,List.length_cons]
      have := R b x d y i u
      omega

theorem route_points (g : α → V) (k : ℕ) (s : Boundary) (t : Tagged α) (a b c d : α) :
    ((routes t a b c d).map (evaluate g k s)).flatMap Row.points =
      t.points s (instructions g k t a b c d) := by
  induction t generalizing s a b c d with
  | tip => rfl
  | fork x y l r L R =>
    simp only [routes,List.map_cons,List.map_append,List.map_map,Function.comp_def,
      prepend_true,prepend_false,List.flatMap_cons,List.flatMap_append,L,R]
    rfl

theorem root_faces (u : Site α) (l r : Bool)
    (p : Placed s u.a u.b u.c u.d h) (ok : Certified s (u.request g k))
    (xf : (front s (u.request g k)).point = h u.x)
    (yb : (back s (u.request g k)).point = h u.y) :
    ∀ j ∈ (evaluate g k s ⟨[],u,l,r⟩).faces, j.Valid h := by
  obtain ⟨ha,hb,hc,hd⟩ := p
  intro j hj
  let z := evaluate g k s ⟨[],u,l,r⟩
  have m : j ∈ z.center ∨ j ∈ z.left ∨ j ∈ z.right := by
    change j ∈ z.faces at hj
    unfold Row.faces at hj
    split_ifs at hj <;> simp only [List.mem_append,List.not_mem_nil,or_false] at hj <;> tauto
  simp only [Row.center,Row.left,Row.right,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl)|(rfl|rfl)|(rfl|rfl)
  · exact ⟨ha,hb,xf,ok.frontFace⟩
  · exact ⟨hc,hd,yb,ok.backFace⟩
  · exact ⟨ha,hc,xf,ok.nearA⟩
  · exact ⟨hc,xf,yb,ok.farA⟩
  · exact ⟨hb,hd,xf,ok.nearB⟩
  · exact ⟨hd,xf,yb,ok.farB⟩

theorem route_faces (p : Placed s a b c d h) (v : t.built s h (instructions g k t a b c d)) :
    ∀ j ∈ ((routes t a b c d).map (evaluate g k s)).flatMap Row.faces, j.Valid h := by
  induction t generalizing s a b c d with
  | tip => simp [routes]
  | fork x y l r L R =>
    simp only [routes,List.map_cons,List.map_append,List.map_map,Function.comp_def,
      prepend_true,prepend_false,List.flatMap_cons,List.flatMap_append,List.mem_append]
    obtain ⟨ha,hb,hc,hd⟩ := p
    obtain ⟨ok,xf,yb,lv,rv⟩ := v
    intro j hj
    rcases hj with m|m|m
    · exact root_faces ⟨a,b,c,d,x,y⟩ (ends l) (ends r) ⟨ha,hb,hc,hd⟩ ok xf yb j m
    · exact L (s:=childA s (proposal (g a) (g b) (g c) (g d) (g x) (g y) k))
        (a:=a) (b:=x) (c:=c) (d:=y) ⟨ha,xf,hc,yb⟩ lv j m
    · exact R (s:=childB s (proposal (g a) (g b) (g c) (g d) (g x) (g y) k))
        (a:=b) (b:=x) (c:=d) (d:=y) ⟨hb,xf,hd,yb⟩ rv j m

#print axioms route_points
#print axioms route_faces
end SaddleMount.TrianglePair.Approx.Quant
