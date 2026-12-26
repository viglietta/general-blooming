import AxisTransfer

noncomputable section
namespace TriangleTree.Book.Attach.AxisChart
open SaddleKin FreeNet Backbone
open SaddleShell (Point sqDist volume)
open TriangleTree.Deform
set_option maxHeartbeats 380000
variable {r : ℝ} {a b : V} (h : Data r a b)

def matrix : Point →ₗ[ℝ] Point where
  toFun := columns (coeff h V.x) (coeff h V.y) (coeff h V.z)
  map_add' := by
    intro p q
    simp only [columns,Prod.fst_add,Prod.snd_add,add_smul]
    abel
  map_smul' := by
    intro t p
    simp only [columns,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,smul_add,
      smul_smul]

def changeBasis : Point ≃ₜ Point where
  toFun := forward h
  invFun := backward h
  left_inv := back_read h
  right_inv := read_back h
  continuous_toFun := by
    have f := (frame h).basis.continuous
    exact f.snd.snd.prodMk (f.fst.prodMk f.snd.fst)
  continuous_invFun := by
    exact (frame h).basis.symm.continuous.comp
      (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst))

theorem lin (p : Point) : forward h p = matrix h p + forward h 0 := by
  have e := difference h p 0
  rw [sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

variable {ι : Type} [Fintype ι] (K : Set (Set ι)) (p : ι → Point)

theorem carries (u : ι → ℝ) (t : total u = 1) :
    forward h (place p u) = place (forward h ∘ p) u := by
  rw [lin h]
  have z : forward h ∘ p = fun i => matrix h (p i) + forward h 0 := funext fun i => lin h (p i)
  rw [z]
  simp only [place,smul_add,map_sum,map_smul,Finset.sum_add_distrib]
  unfold total at t
  rw [← Finset.sum_smul,t,one_smul]

theorem carries_mesh : Moves K p (forward h ∘ p) (changeBasis h) :=
  fun u _ t => carries h p u t

variable {K p}

theorem transfers (b : BoundsBall (mesh K p)) :
    BoundsBall (mesh K (forward h ∘ p)) := by
  rw [←(carries_mesh h K p).image]
  exact b.map _

theorem separates {d : ℝ} (g : Gap K p d) :
    Gap K (forward h ∘ p) (d/2) := by
  intro u v hu hv z e f
  rw [← carries h p u e,← carries h p v f]
  have w := control h (forward h (place p u)) (place p v)
  rw [back_read] at w
  linarith only [w,g u v hu hv z e f]

#print axioms transfers
#print axioms separates
end TriangleTree.Book.Attach.AxisChart
end
