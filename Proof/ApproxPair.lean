import ApproxEdge
import ApproxMeet
import IntegerTriangleHeight

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open Filter Topology ExplicitNormal EffectivePlane

def Near (p : ℕ → V) (a : R) := Tendsto (fun i => lift (p i)) atTop (𝓝 a)
def Ready (p q n : ℕ → V) := ∀ᶠ i in atTop, Seed (p i) (q i) (n i)
def Small (p : ℕ → V) := ∀ i, Bound i (p i)

theorem edge {p q n : ℕ → V} {a b x u : R}
    (hp : Near p a) (hq : Near q b) (h : Ready p q n) (nd : a ≠ b)
    (hu : len u = 1) (ha : inner (a-x) u = 0) (hb : inner (b-x) u = 0) :
    ∃ z : ℕ → V, Small z ∧
      Tendsto (fun i => lift (pencil (n i) (p i) (q i) (z i)).1) atTop (𝓝 u) ∧
      Tendsto (fun i => ((pencil (n i) (p i) (q i) (z i)).2 : ℝ)) atTop (𝓝 (inner x u)) := by
  have e (v : R) : inner (v-x) u = inner v u - inner x u := by
    simp [inner]
    ring
  rw [e,sub_eq_zero] at ha hb
  have orth : inner (b-a) u = 0 := by
    have k : inner (b-a) u = inner b u - inner a u := by simp [inner]; ring
    rw [k,ha,hb,sub_self]
  obtain ⟨z,t,k⟩ := approximants hu
  rw [← ha]
  exact ⟨z,t,pencil_tendsto hp hq nd hu orth k h⟩

def threePlanes (a b c d ab ac bd f l r : V) : Triple :=
  ⟨pencil ab a b f, pencil ac a c l, pencil bd b d r⟩

theorem solve_near {p q m n s t u : ℕ → V} {a b c d x : R}
    (hp : Near p a) (hq : Near q b) (hm : Near m c) (hn : Near n d)
    (hs : Ready p q s) (ht : Ready p m t) (hu : Ready q n u)
    (h : triple (a-x) (b-x) (c-x) ≠ 0) (k : triple (a-x) (b-x) (d-x) ≠ 0) :
    ∃ f l r : ℕ → V, Small f ∧ Small l ∧ Small r ∧
      let e := fun i => threePlanes (p i) (q i) (m i) (n i) (s i) (t i) (u i) (f i) (l i) (r i)
      (∀ᶠ i in atTop, (e i).good) ∧ Near (fun i => (e i).point) x := by
  have ab : a ≠ b := by intro eq; apply h; rw [eq]; unfold triple crossR inner; ring
  have ac : a ≠ c := by intro eq; apply h; rw [eq]; unfold triple crossR inner; ring
  have bd : b ≠ d := by intro eq; apply k; rw [eq]; unfold triple crossR inner; ring
  obtain ⟨i,j,g,w,y,z,ia,ib,ja,jc,gb,gd,det⟩ := normals h k
  obtain ⟨f,bf,nf,df⟩ := edge hp hq hs ab w ia ib
  obtain ⟨l,bl,nl,dl⟩ := edge hp hm ht ac y ja jc
  obtain ⟨r,br,nr,dr⟩ := edge hq hn hu bd z gb gd
  exact ⟨f,l,r,bf,bl,br,meet_limit
    (t:=fun i => threePlanes (p i) (q i) (m i) (n i) (s i) (t i) (u i) (f i) (l i) (r i))
    nf nl nr df dl dr det⟩

structure Quad where
  a : R
  b : R
  c : R
  d : R

def Tracks (s : ℕ → Boundary) (q : Quad) :=
  Near (fun i => (s i).a) q.a ∧ Near (fun i => (s i).b) q.b ∧
  Near (fun i => (s i).c) q.c ∧ Near (fun i => (s i).d) q.d ∧
  (∀ᶠ i in atTop, (s i).Valid)

structure Regular (q : Quad) (x y : R) : Prop where
  one : triple (q.a-x) (q.b-x) (q.c-x) ≠ 0
  two : triple (q.a-x) (q.b-x) (q.d-x) ≠ 0
  three : triple (q.c-y) (q.d-y) (x-y) ≠ 0

def Quad.left (q : Quad) (x y : R) : Quad := ⟨q.a,x,q.c,y⟩
def Quad.right (q : Quad) (x y : R) : Quad := ⟨q.b,x,q.d,y⟩

theorem pair_approx {s : ℕ → Boundary} {q : Quad} {x y : R}
    (h : Tracks s q) (r : Regular q x y) :
    ∃ z : ℕ → Request, (∀ i, (z i).Small i) ∧
      (∀ᶠ i in atTop, Certified (s i) (z i)) ∧
      Tracks (fun i => childA (s i) (z i)) (q.left x y) ∧
      Tracks (fun i => childB (s i) (z i)) (q.right x y) := by
  obtain ⟨a,b,c,d,v⟩ := h
  obtain ⟨f,l,w,bf,bl,bw,k⟩ := solve_near
    (s:=fun i => (s i).ab) (t:=fun i => (s i).ac) (u:=fun i => (s i).bd)
    a b c d (v.mono fun _ t => t.front) (v.mono fun _ t => t.left)
    (v.mono fun _ t => t.right) r.one r.two
  let F := fun i => threePlanes (s i).a (s i).b (s i).c (s i).d (s i).ab (s i).ac (s i).bd
    (f i) (l i) (w i)
  have good : ∀ᶠ i in atTop, (F i).good := k.1
  have nx : Near (fun i => (F i).point) x := k.2
  have ca : Ready (fun i => (s i).c) (fun i => (F i).point) (fun i => (F i).left.1) := by
    exact (v.and good).mono fun i t => (join (x:=l i) t.1.left (Triple.hits t.2).2.1).last
  have db : Ready (fun i => (s i).d) (fun i => (F i).point) (fun i => (F i).right.1) := by
    exact (v.and good).mono fun i t => (join (x:=w i) t.1.right (Triple.hits t.2).2.2).last
  obtain ⟨g,m,n,bg,bm,bn,j⟩ := solve_near (s:=fun i => (s i).cd) c d nx nx
    (v.mono fun _ t => t.back) ca db r.three r.three
  let z : ℕ → Request := fun i => ⟨f i,l i,w i,g i,m i,n i⟩
  have ok : ∀ᶠ i in atTop, Certified (s i) (z i) :=
    ((v.and good).and j.1).mono fun i t => advance (s i) (z i) t.1.1 t.1.2 t.2
  have ny : Near (fun i => (back (s i) (z i)).point) y := j.2
  refine ⟨z,fun i => ⟨bf i,bl i,bw i,bg i,bm i,bn i⟩,ok,?_,?_⟩
  · exact ⟨a,nx,c,ny,ok.mono fun _ t => t.nextA⟩
  · exact ⟨b,nx,d,ny,ok.mono fun _ t => t.nextB⟩

#print axioms pair_approx
end SaddleMount.TrianglePair.Approx
