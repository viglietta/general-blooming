import PolygonRootMatch

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary

def mix (p q : Point) (u : ℝ) : Point := ((1-u)*p.1+u*q.1,(1-u)*p.2+u*q.2)

structure Chart where
  f : Point → Point
  affine : ∀ p q u, f (mix p q u) = mix (f p) (f q) u
  inj : Function.Injective f

namespace Chart
variable (C : Chart)

theorem aff (p q : Point) {a b : ℝ} (h : a+b=1) :
    C.f (a • p + b • q) = a • C.f p + b • C.f q := by
  rw [show a = 1-b by linarith]
  exact C.affine _ _ _

theorem hull (s : Set Point) :
    convexHull ℝ (C.f '' s) = C.f '' convexHull ℝ s := by
  apply Set.Subset.antisymm
  · refine convexHull_min (Set.image_mono (subset_convexHull ℝ s)) ?_
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb h
    exact ⟨_,convex_convexHull ℝ s hp hq ha hb h,C.aff p q h⟩
  · apply Set.image_subset_iff.mpr
    refine convexHull_min (fun x hx => subset_convexHull ℝ _ ⟨x,hx,rfl⟩) ?_
    intro p hp q hq a b ha hb h
    change C.f _ ∈ convexHull ℝ (C.f '' s)
    rw [C.aff p q h]
    exact convex_convexHull ℝ (C.f '' s) hp hq ha hb h

def o := C.f (0,0)
def x : Point := C.f (1,0) - C.o
def y : Point := C.f (0,1) - C.o

theorem form (p : Point) :
    C.f p = (C.o.1+p.1*C.x.1+p.2*C.y.1,C.o.2+p.1*C.x.2+p.2*C.y.2) := by
  have h : p = mix (mix (0,0) (1,0) (2*p.1)) (mix (0,0) (0,1) (2*p.2)) (1/2) := by
    apply Prod.ext <;> simp only [mix] <;> ring
  conv => lhs; rw [h,C.affine,C.affine,C.affine]
  apply Prod.ext <;> simp only [mix,x,y,o,Prod.fst_sub,Prod.snd_sub] <;> ring

def det := C.x.1*C.y.2-C.x.2*C.y.1

theorem scale (a b c : Point) : turn (C.f a) (C.f b) (C.f c) = C.det * turn a b c := by
  rw [C.form a,C.form b,C.form c]
  simp only [turn,det]
  ring

theorem regular : C.det ≠ 0 := by
  intro h
  unfold det at h
  have h1 : C.f (C.y.1,-C.x.1) = C.o := by
    rw [C.form]; apply Prod.ext <;> simp only <;> linarith
  have h2 : C.f (C.y.2,-C.x.2) = C.o := by
    rw [C.form]; apply Prod.ext <;> simp only <;> linarith
  have h3 : C.f (1,0) = C.o := by
    have hx := congrArg Prod.snd (C.inj h1)
    have hy := congrArg Prod.snd (C.inj h2)
    simp only [x,Prod.snd_sub,Prod.fst_sub] at hx hy
    exact Prod.ext (by linarith) (by linarith)
  exact one_ne_zero (congrArg Prod.fst (C.inj h3))

variable {K : Set Point} (P : Outline K)

include P in
theorem full : (interior (C.f '' K)).Nonempty := by
  obtain ⟨a⟩ := P.inhabited
  let b := P.next a
  let c := P.next b
  have ac : a ≠ c := by simpa [b,c] using P.distinct (P.next a)
  have h : 0 < turn a.val b.val c.val :=
    (P.edge_next a).support c ac (P.edge_next b).diff
  have cv : Convex ℝ (C.f '' K) := by
    rw [← P.hull,← C.hull]; exact convex_convexHull _ _
  have mem (j : P.Vertex) : C.f j.val ∈ C.f '' K := ⟨_,P.mem j,rfl⟩
  rcases C.regular.lt_or_gt with e|e
  · apply Root.triangle_interior cv (mem a) (mem c) (mem b)
    rw [Boundary.flip,C.scale]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos e h)
  · apply Root.triangle_interior cv (mem a) (mem b) (mem c)
    rw [C.scale]
    exact mul_pos e h

def convert : Outline (C.f '' K) := by
  classical
  refine ⟨P.verts.image C.f,?_,C.full P,?_⟩
  · rw [Finset.coe_image,C.hull,P.hull]
  · intro p hp bad
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    apply P.needed x hx
    have sub : ((P.verts.image C.f : Finset Point) : Set Point) \ {C.f x} ⊆
        C.f '' ((P.verts : Set Point) \ {x}) := by
      rw [Finset.coe_image]
      rintro _ ⟨⟨y,hy,rfl⟩,ne⟩
      exact ⟨y,⟨hy,fun e => ne (congrArg C.f e)⟩,rfl⟩
    have u := convexHull_mono (𝕜:=ℝ) sub bad
    rw [C.hull] at u
    obtain ⟨y,hy,he⟩ := u
    exact C.inj he ▸ hy

def vert (i : P.Vertex) : (C.convert P).Vertex :=
  ⟨C.f i.val,by
    classical
    exact Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩

theorem faithful : Function.Injective (C.vert P) :=
  fun _ _ h => Subtype.ext (C.inj (congrArg Subtype.val h))

theorem onto : Function.Surjective (C.vert P) := by
  classical
  intro k
  have mem : k.val ∈ P.verts.image C.f := k.property
  obtain ⟨p,hp,e⟩ := Finset.mem_image.mp mem
  exact ⟨⟨p,hp⟩,Subtype.ext e⟩

theorem size : (C.convert P).verts.card = P.verts.card := by
  classical
  exact Finset.card_image_of_injective _ C.inj

theorem forward (h : 0 < C.det) (i : P.Vertex) :
    (C.convert P).next (C.vert P i) = C.vert P (P.next i) := by
  apply (C.convert P).next_unique
  refine ⟨(C.faithful P).ne (P.edge_next i).diff,?_⟩
  intro k ik nk
  obtain ⟨j,rfl⟩ := C.onto P k
  change 0 < turn (C.f _) (C.f _) (C.f _)
  rw [C.scale]
  exact mul_pos h ((P.edge_next i).support j
    (fun e => ik (congrArg (C.vert P) e)) (fun e => nk (congrArg (C.vert P) e)))

theorem reverse (h : C.det < 0) (i : P.Vertex) :
    (C.convert P).next (C.vert P (P.next i)) = C.vert P i := by
  apply (C.convert P).next_unique
  refine ⟨(C.faithful P).ne (P.edge_next i).diff.symm,?_⟩
  intro k nk ik
  obtain ⟨j,rfl⟩ := C.onto P k
  change 0 < turn (C.f _) (C.f _) (C.f _)
  rw [cycle,Boundary.flip,C.scale]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos h ((P.edge_next i).support j
    (fun e => ik (congrArg (C.vert P) e)) (fun e => nk (congrArg (C.vert P) e))))

def start (i : P.Vertex) := C.vert P (if 0 < C.det then i else P.next i)
def param (u : ℝ) := if 0 < C.det then u else 1-u

theorem segment (i : P.Vertex) (u : ℝ) :
    mix (C.start P i).val ((C.convert P).next (C.start P i)).val (C.param u) =
      C.f (mix i.val (P.next i).val u) := by
  rw [C.affine]
  unfold start param
  rcases C.regular.lt_or_gt with h|h
  · simp only [h.not_gt,ite_false,C.reverse P h]
    simp [mix,vert,add_comm]
  · simp only [h,ite_true,C.forward P h]; rfl

#print axioms SaddlePolygon.Ortho.Chart.convert
#print axioms SaddlePolygon.Ortho.Chart.segment

end Chart
end SaddlePolygon.Ortho
