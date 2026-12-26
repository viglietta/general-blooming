import GateGeoPlane
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word}

open Set

def line (p q : Point) := range (mix3 p q)

theorem line_convex (p q : Point) : Convex ℝ (line p q) := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ a b _ _ eq
  refine ⟨a*u+b*v,?_⟩
  ext <;> simp [mix3]
  · linear_combination -p.1*eq
  · linear_combination -p.2.1*eq
  linear_combination -p.2.2*eq

theorem no_triangle {p q : Point} {S : Set Point} (h : S ⊆ line p q) : ¬ HasTriangle S := by
  rintro ⟨a,x,b,y,c,z,n,l⟩
  obtain ⟨u,rfl⟩ := h x
  obtain ⟨v,rfl⟩ := h y
  obtain ⟨w,rfl⟩ := h z
  have ne : v-u ≠ 0 := sub_ne_zero.mpr (fun k => n (by rw [k]))
  apply l ((w-u)/(v-u))
  ext <;> simp [mix3] <;> field_simp <;> ring

theorem triangle_hull {A : Set Point} :
    HasTriangle (convexHull ℝ A) ↔ HasTriangle A := by
  constructor
  · intro m
    by_contra h
    have u : ∃ p q, A ⊆ line p q := by
      by_cases w : A.Nonempty
      · obtain ⟨p,hp⟩ := w
        by_cases e : ∃ q ∈ A, p ≠ q
        · obtain ⟨q,hq,d⟩ := e
          refine ⟨p,q,?_⟩
          intro x hx
          by_contra n
          exact h ⟨p,hp,q,hq,x,hx,d,fun i k => n ⟨i,k.symm⟩⟩
        refine ⟨p,p,fun x hx => ⟨0,?_⟩⟩
        have t : p = x := by_contra fun l => e ⟨x,hx,l⟩
        simp [mix3,t]
      exact ⟨0,0,fun x hx => (w ⟨x,hx⟩).elim⟩
    obtain ⟨p,q,e⟩ := u
    exact no_triangle (convexHull_min e (line_convex _ _)) m
  rintro ⟨p,hp,q,hq,r,hr,v⟩
  exact ⟨p,subset_convexHull ℝ A hp,q,subset_convexHull ℝ A hq,r,subset_convexHull ℝ A hr,v⟩

def along (f : Point → ℝ) (p q x : Point) :=
  x = mix3 p q ((f x - f p)/(f q - f p))

theorem triangle_test (p q x : Point) (n : p ≠ q) :
    (∀ r, x ≠ mix3 p q r) ↔
      ¬(along Prod.fst p q x ∨ along (fun v => v.2.1) p q x ∨ along (fun v => v.2.2) p q x) := by
  constructor
  · rintro y (u|u|u) <;> exact y _ u
  intro y r e
  subst x
  apply y
  have h (a b : ℝ) (g : a ≠ b) : ((1-r)*a+r*b-a)/(b-a) = r :=
    (div_eq_iff (sub_ne_zero.mpr g.symm)).mpr (by ring)
  by_cases f : p.1 = q.1
  · right
    by_cases g : p.2.1 = q.2.1
    · right
      have z : p.2.2 ≠ q.2.2 := fun k => n (Prod.ext f (Prod.ext g k))
      unfold along
      rw [show ((mix3 p q r).2.2-p.2.2)/(q.2.2-p.2.2) = r from h _ _ z]
    left
    unfold along
    rw [show ((mix3 p q r).2.1-p.2.1)/(q.2.1-p.2.1) = r from h _ _ g]
  left
  unfold along
  rw [show ((mix3 p q r).1-p.1)/(q.1-p.1) = r from h _ _ f]

variable {p q v : X → Point} {r : X → ℝ} {S T : X → Set Point}

theorem Coord.mix (a : Coord s p) (b : Coord s q) (k : RealQ s r) :
    Coord s (fun x => mix3 (p x) (q x) (r x)) :=
  let l := (RealQ.one s).sub k
  ⟨(l.mul a.1).add (k.mul b.1),(l.mul a.2.1).add (k.mul b.2.1),
    (l.mul a.2.2).add (k.mul b.2.2)⟩

theorem Coord.triple (a : Coord s p) (b : Coord s q) (c : Coord s v) :
    Can s (fun x => p x ≠ q x ∧ ∀ t, v x ≠ mix3 (p x) (q x) t) :=
  let u := c.equal (a.mix b ((c.1.sub a.1).div (b.1.sub a.1)))
  let l := c.equal (a.mix b ((c.2.1.sub a.2.1).div (b.2.1.sub a.2.1)))
  let w := c.equal (a.mix b ((c.2.2.sub a.2.2).div (b.2.2.sub a.2.2)))
  ((a.equal b).no.both (u.either (l.either w)).no).change fun x =>
    and_congr_right (fun h => (triangle_test _ _ _ h).symm)

theorem Cloud.triangle (h : Cloud s S) : Can s (fun x => HasTriangle (convexHull ℝ (S x))) := by
  apply Can.change (p:=fun x => HasTriangle (S x)) _ (fun x => triangle_hull.symm)
  apply h.some (fun x p => ∃ q ∈ S x, ∃ v ∈ S x, p ≠ q ∧ ∀ t, v ≠ mix3 p q t)
  intro Y t f u p a _
  apply (h.lift u).some (fun y q => ∃ v ∈ S (f y), p y ≠ q ∧ ∀ t, v ≠ mix3 (p y) q t)
  intro Z r g l q b _
  apply (h.lift (u.lift g l)).some
    (fun z v => p (g z) ≠ q z ∧ ∀ t, v ≠ mix3 (p (g z)) (q z) t)
  intro W m i o v c _
  exact (a.lift (l.lift i o)).triple (b.lift o) c

#print axioms Cloud.triangle
end ContinuousBlooming.Drawings.Integer.Gate
end
