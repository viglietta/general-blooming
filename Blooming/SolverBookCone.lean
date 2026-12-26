import SolverBookConeBound

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount
open Attach Crossing FanSample FanSample.Junction
open scoped Classical
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 512
variable {n i : ℕ} {E : Type} [Fintype E] {r : ℝ} {p o : V}
    (G : Incidence E n) (S : Space r n) (d : Side)

structure Cone (d : Side) (o p : V) : Prop where
  width : |d.X p - d.X o| ≤ (d.Y p - d.Y o) / 20
  depth : |p.z - o.z| ≤ (d.Y p - d.Y o) / 20

theorem Cone.nonneg {d : Side} (u : Cone d o p) : 0 ≤ d.Y p - d.Y o :=
  by linarith only [u.width,abs_nonneg (d.X p - d.X o)]

theorem Cone.apex {d : Side} (u : Cone d o p) (y : d.Y p - d.Y o ≤ 0) : p = o := by
  have x := abs_le.mp u.width
  have z := abs_le.mp u.depth
  have w := u.nonneg
  cases d <;> simp only [Side.X,Side.Y] at x z w y <;> ext <;> linarith

theorem cone_convex (o : V) :
    Convex ℝ {q : SaddleShell.Point | Cone d o (SaddleKin.point q)} := by
  rintro p ⟨a,b⟩ q ⟨c,e⟩ x y u w eq
  have k {i j m z v t : ℝ}
      (a : |i-v| ≤ (m-t)/20) (c : |j-v| ≤ (z-t)/20) :
      |x*i+y*j-v| ≤ (x*m+y*z-t)/20 := by
    have f := mul_le_mul_of_nonneg_left (abs_le.mp a).1 u
    have g := mul_le_mul_of_nonneg_left (abs_le.mp c).1 w
    have h := mul_le_mul_of_nonneg_left (abs_le.mp a).2 u
    have l := mul_le_mul_of_nonneg_left (abs_le.mp c).2 w
    rw [abs_le]
    constructor <;> linarith only [f,g,h,l,congrArg (· * v) eq,congrArg (· * t) eq]
  constructor
  · cases d <;> simpa only [Side.X,Side.Y,SaddleKin.point,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using k a c
  cases d <;> simpa only [Side.X,Side.Y,SaddleKin.point,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using k b e

theorem cone_of_depth (s : Pair.Small r) (h : Front.depth r o = 0)
    (x : |d.X p - d.X o| ≤ (d.Y p - d.Y o) / 100)
    (z : |Front.depth r p| ≤ (d.Y p - d.Y o) / 100) : Cone d o p := by
  have u : 0 ≤ d.Y p - d.Y o := by linarith only [x,abs_nonneg (d.X p - d.X o)]
  have a : |(p.x - p.y) - (o.x - o.y)| ≤ 2 * (d.Y p - d.Y o) := by
    cases d <;> simp only [Side.X,Side.Y] at u x ⊢ <;> rw [abs_le] <;>
      constructor <;> linarith only [u,abs_le.mp x]
  have e := Pair.abs_prod (abs_of_pos (pow_pos s.pos 10)).le a
  have b := mul_le_mul_of_nonneg_right (s.drop 10 0) u
  refine ⟨x.trans (by linarith only [u]),?_⟩
  unfold Front.depth Q at h z
  rw [abs_le]
  constructor <;> linarith only [h,u,abs_le.mp z,abs_le.mp e,b]

theorem station_cone (h : i ≤ n) :
    Cone d (vertex (track G S d) d r n) (vertex (track G S d) d r i) := by
  let C := track G S d
  have a := station_drift G S d h
  have u : 0 ≤ C.time n - C.time i :=
    sub_nonneg.mpr ((times C h).2.trans C.ends.2.1.ge)
  have v := mul_nonneg (reach_pos S.pos).le u
  apply cone_of_depth d S.toSmall (vertex_on C d r n)
  · have k (j : ℕ) : d.X (vertex C d r j) = C.place j := by cases d <;> rfl
    change |d.X (vertex C d r i) - d.X (vertex C d r n)| ≤ _
    rw [k i,k n]
    simp only [vertex,transverse,travel]
    linarith only [a,v]
  rw [show Front.depth r (vertex (track G S d) d r i) = 0 from vertex_on _ _ _ _,abs_zero]
  simp only [vertex,transverse,travel]
  linarith only [v]

theorem blade_cone (h : i < n) (P : Surface (track G S d) d r i p) (x : ℝ) :
    Cone d (vertex (track G S d) d r n) (image G S d i x p) := by
  let C := track G S d
  let W := image G S d i x p
  have a := drift G S d h P x
  dsimp only at a
  have k : d.X (vertex C d r n) = C.place n := by cases d <;> rfl
  have f : d.Y W - d.Y (vertex C d r n) = reach r * (C.time n - countAt d r W) := by
    have pr := S.pos
    simp only [vertex,transverse,travel,reach,countAt]
    field_simp
    ring
  apply cone_of_depth d S.toSmall (vertex_on C d r n)
  · change |d.X W - d.X (vertex C d r n)| ≤ (d.Y W - d.Y (vertex C d r n))/100
    rw [k,f]
    exact a.1
  change |Front.depth r W| ≤ (d.Y W - d.Y (vertex C d r n))/100
  rw [f]
  exact a.2

#print axioms station_cone
#print axioms blade_cone
end TriangleTree.Book.Clear
