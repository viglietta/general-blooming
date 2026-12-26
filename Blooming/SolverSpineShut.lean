import SolverSpineCoordinates

noncomputable section
namespace TriangleTree.Book.Spine
open SaddleShell (Point)

def edge (f : Face) := f.lo - f.hi

def radial (f : Face) := f.apex - f.hi

def aligned (f g : Face) := side (edge f) (radial f) (radial g)

def opening (f g : Face) := turn (edge f) (radial f) (radial g)

theorem bary (f : Face) (a b : ℝ) :
    f.atPoint ⟨a,b⟩ - f.hi = a • radial f + b • edge f := by
  ext <;> simp [Face.atPoint,radial,edge,Prod.smul_fst,Prod.smul_snd] <;> ring

variable {ι : Type} {P : ι → Face} {i j : ι}

structure Hinge (P : ι → Face) (i j : ι) : Prop where
  distinct : i ≠ j
  lo : (P j).lo = (P i).lo
  hi : (P j).hi = (P i).hi

theorem Hinge.shut (H : Hinge P i j) (ha : 0 < area (edge (P i)) (radial (P i)))
    (hs : 0 < aligned (P i) (P j)) (ht : opening (P i) (P j) = 0) : Shut P := by
  obtain ⟨a,b,pa,e⟩ := positive_coordinates ha hs ht
  refine ⟨i,j,a,b,H.distinct,pa,H.lo,H.hi,?_⟩
  rw [← bary] at e
  change (P j).apex - (P j).hi = _ at e
  rw [H.hi] at e
  simpa only [sub_add_cancel] using congrArg (fun p => p + (P i).hi) e

theorem Hinge.collision (H : Hinge P i j) (ha : 0 < area (edge (P i)) (radial (P i)))
    (hs : 0 < aligned (P i) (P j)) (ht : opening (P i) (P j) = 0) : ¬ Safe P :=
  shut_hit (H.shut ha hs ht)

theorem Hinge.shut_frame (H : Hinge P i j) {u v : Point} {s t r q c d : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hc : 0 < c) (hd : d = 0)
    (R : radial (P i) = s • edge (P i) + r • u)
    (L : radial (P j) = t • edge (P i) + q • (c • u + d • v)) : Shut P := by
  let a := q*c/r
  have pa : 0 < a := div_pos (mul_pos hq hc) hr
  have eq : a*r = q*c := div_mul_cancel₀ _ hr.ne'
  refine ⟨i,j,a,t-a*s,H.distinct,pa,H.lo,H.hi,?_⟩
  have g : radial (P j) = (P i).atPoint ⟨a,t-a*s⟩ - (P i).hi := by
    rw [bary,L,R,hd,zero_smul,add_zero,smul_smul,← eq]
    ext <;> simp [Prod.smul_fst,Prod.smul_snd] <;> ring
  change (P j).apex - (P j).hi = _ at g
  rw [H.hi] at g
  simpa only [sub_add_cancel] using congrArg (fun p => p + (P i).hi) g

end TriangleTree.Book.Spine
