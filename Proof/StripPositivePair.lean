import StripPositiveOrder

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell.DividerMotion
open SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {d m : ℕ} {J : SingleCut.Instance m} {i : Tile J}
namespace Cycle
open SaddleShell (Placement mix3 sqDist UnitRange)
local notation "P3" => SaddleShell.Point

def bar (x y : P3) := {p | ∃ u ∈ UnitRange, mix3 x y u = p}

theorem exchange {x y : P3} : bar x y ⊆ bar y x := by
  rintro _ ⟨u,h,rfl⟩
  refine ⟨1-u,⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩,?_⟩
  simp only [mix3,sub_sub_cancel,add_comm]

theorem reverse (x y : P3) : bar x y = bar y x := Set.Subset.antisymm exchange exchange

theorem read (C : Cycle d) (F : Placement) (k : Fin d) :
    (C.original F).foot (C.edge F k) = bar (C.spatial F k) (C.spatial F (step k)) := by
  have h (A : Original) (i : A.Edge) : A.foot i = bar (A.corner i false) (A.corner i true) :=
    Set.ext (A.foot_iff i)
  rw [h]
  rcases C.edge_spec F k with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,reverse]

structure Seated (C : Cycle d) (F : Placement) (k : Fin d) (f : P3 → P3) : Prop where
  height : ∀ P, (f (F.f P)).2.1 = P.2.2
  enter : (f (C.spatial F k)).1 = 0
  exit : (f (C.spatial F (step k))).1 = 0
  sign : ∀ j, 0 ≤ (f (C.spatial F j)).1

variable {C : Cycle d} {F : Placement} {k : Fin d} {f : P3 → P3}

theorem Seated.support (s : C.Seated F k f) (h : ∀ p q, sqDist (f p) (f q) = sqDist p q) :
    (C.original F).Support (C.edge F k) f := by
  have affine (p q : P3) (u : ℝ) : f (mix3 p q u) = mix3 (f p) (f q) u := by
    apply Placement.dist_zero
    rw [Placement.mix_dist,h,h,h,← Placement.mix_dist]
    simp [sqDist]
  refine ⟨s.height,?_,?_⟩
  · rw [read]
    rintro _ ⟨u,_,rfl⟩
    rw [affine]
    simp only [mix3,s.enter,s.exit,mul_zero,add_zero]
  rintro _ ⟨x,hx,rfl⟩
  let U := {z : Point | 0 ≤ (f (F.f (z.1,z.2,0))).1}
  have H : C.hull ⊆ U := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      exact s.sign j
    intro x hx y hy a b ha hb e
    change 0 ≤ (f (F.f (x.1,x.2,0))).1 at hx
    change 0 ≤ (f (F.f (y.1,y.2,0))).1 at hy
    change 0 ≤ (f (F.f ((a • x+b • y).1,(a • x+b • y).2,0))).1
    rw [show ((a • x+b • y).1,(a • x+b • y).2,(0:ℝ)) =
        mix3 (x.1,x.2,0) (y.1,y.2,0) b by
      simp only [mix3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        (eq_sub_iff_add_eq.mpr e).symm,mul_zero,add_zero],F.affine,affine]
    exact add_nonneg (mul_nonneg ((eq_sub_iff_add_eq.mpr e) ▸ ha) hx) (mul_nonneg hb hy)
  exact H hx

structure Join {n : ℕ} (C : Cycle d) (F : Placement) (k : Fin d)
    (D : Cycle n) (G : Placement) (j : Fin n) (q : Joint) : Prop where
  left : C.Seated F k q.frame
  right : D.Seated G j (Placement.reflected q.start ∘ q.frame)
  ends : (C.spatial F k = D.spatial G j ∧ C.spatial F (step k) = D.spatial G (step j)) ∨
    (C.spatial F k = D.spatial G (step j) ∧ C.spatial F (step k) = D.spatial G j)

def Join.pair {n : ℕ} {D : Cycle n} {G : Placement} {j : Fin n} {q : Joint}
    (a : Join C F k D G j q) : (C.original F).Pair (D.original G) q :=
  Original.Pair.of_foot _ _ _ (C.edge F k) (D.edge G j)
    (a.left.support q.rigid)
    (a.right.support (fun p r => (Placement.reflected_rigid q.start _ _).trans (q.rigid p r))) (by
      rw [read,read]
      rcases a.ends with ⟨u,v⟩|⟨u,v⟩
      · rw [u,v]
      rw [u,v,reverse])

#print axioms Join.pair
end Cycle
end PairedInteger.Strip.Topology
end
