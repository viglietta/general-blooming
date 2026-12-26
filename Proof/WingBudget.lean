import WingRay

namespace SaddleMount.TrianglePair.Wing
open ExplicitNormal EffectivePlane Develop Approx.Quant

structure Shot where
  frontRay : V
  frontNormal : V
  anchor : V
  rearRay : V
  rearNormal : V

abbrev Pair := V × V

def shoot (v : Pair) (s : Shot) : Pair :=
  let x := projectRay v.1 s.frontRay s.anchor s.frontNormal
  (x, projectRay v.2 s.rearRay x s.rearNormal)

def Shot.Small (k : ℕ) (s : Shot) :=
  Bound k s.frontRay ∧ Bound k s.frontNormal ∧ Bound k s.anchor ∧
  Bound k s.rearRay ∧ Bound k s.rearNormal

def charge (k : ℕ) := 63*k+22

theorem run_small {k j i : ℕ} {v : Pair} (xs : List Shot) (g : ∀ t ∈ xs, t.Small k)
    (f : Shared j v.1) (b : Shared i v.2) :
    let y := xs.foldl shoot v
    let K := j + xs.length * charge k
    Shared K y.1 ∧ Shared (i + xs.length * charge (K+k)) y.2 := by
  induction xs generalizing j i v with
  | nil => simpa using And.intro f b
  | cons s xs ih =>
    obtain ⟨a,n,p,d,m⟩ := g s (List.mem_cons_self ..)
    have F : Shared (j + charge k) (shoot v s).1 := project_bound f a p n
    let K := j+charge k+xs.length*charge k
    have z : j+charge k ≤ K+k := by unfold K; omega
    have B : Shared (i+charge (K+k)) (shoot v s).2 :=
      project_bound b (d.mono (by omega)) (F.bound.mono z) (m.mono (by omega))
    have h := ih (fun t ht => g _ (List.mem_cons_of_mem s ht)) F B
    have r : j + (s::xs).length * charge k = K := by
      rw [List.length_cons,Nat.succ_mul]
      unfold K
      omega
    have t : i + (s::xs).length * charge (K+k) =
        i+charge (K+k)+xs.length*charge (K+k) := by rw [List.length_cons,Nat.succ_mul]; omega
    dsimp only
    rw [r,t,List.foldl_cons]
    exact h

structure Window (α : Type) where
  a : α
  b : α
  x : α
  c : α
  d : α
  f : α
  y : α
  l : α

variable {α : Type}

def shot (g : α → V) (K : ℕ) (w : Window α) : Shot :=
  ⟨cross (unit (g w.a) (g w.b) (g w.x) K) (unit (g w.a) (g w.c) (g w.x) K),
   unit (g w.b) (g w.c) (g w.x) K, g w.c,
   cross (unit (g w.d) (g w.f) (g w.y) K) (unit (g w.d) (g w.l) (g w.y) K),
   unit (g w.f) (g w.x) (g w.y) K⟩

def shotSize (b K : ℕ) := b + 4*(10*K+16) + 1

theorem shot_small {g : α → V} {b : ℕ} (K : ℕ) (w : Window α)
    (bound : ∀ i, Bound b (g i)) : (shot g K w).Small (shotSize b K) := by
  have norm (a b x : α) : Bound (10*K+16) (unit (g a) (g b) (g x) K) :=
    free_bound (quantize_small _ _)
  have ray (a b x c : α) := (norm a b x).cross_height (norm a c x)
  exact ⟨(ray _ _ _ _).mono (by unfold shotSize; omega),
    (norm _ _ _).mono (by unfold shotSize; omega),(bound _).mono (by unfold shotSize; omega),
    (ray _ _ _ _).mono (by unfold shotSize; omega),(norm _ _ _).mono (by unfold shotSize; omega)⟩

#print axioms shot_small
#print axioms run_small
end SaddleMount.TrianglePair.Wing
