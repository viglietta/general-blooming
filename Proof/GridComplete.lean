import GridTimeList
import PreparedGrid
import LengthBridge

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx
open FreeNet.BitGrid
open FiniteDrawing.Binary (pack)
open TriangleTree.Deform (Four)

theorem abs_height {x : ℝ} {n : ℕ} (h : Height n x) : |x| ≤ 2^n := by
  obtain ⟨p,q,hq,hp,_,e⟩ := h.positive
  have a : (1:ℝ) ≤ q := by exact_mod_cast (show (1:ℤ) ≤ q by omega)
  have b : |(p:ℝ)| ≤ 2^n := by exact_mod_cast hp
  have r := le_mul_of_one_le_left (abs_nonneg x) a
  rw [←abs_of_pos (by linarith : 0 < (q:ℝ)),← abs_mul,e] at r
  exact r.trans b

theorem norm_vcode {x : V} {n : ℕ} (h : (vcode x).length ≤ n) : ‖lift x‖ ≤ 2^n := by
  obtain ⟨a,b,c⟩ := v_height h
  simp only [Prod.norm_def,Real.norm_eq_abs,lift,max_le_iff]
  exact ⟨abs_height a,abs_height b,abs_height c⟩

theorem grid_extent (b : ℕ) (vs : List V) (x : V) (hx : x ∈ vs) :
    ‖lift x‖ ≤ 2^(gridInput b vs).length := by
  have h := tail_limit vcode vs [] (k:=(gridInput b vs).length) (by
    simp only [gridInput,pairWords_length,List.append_nil]
    omega)
  exact norm_vcode (h.2 x hx)

theorem grid_output (b : ℕ) (vs : List V) :
    Grid.Robust b (gridInput b vs).length (Grid.costs b vs.length)
      (fun i => lift (vs.get i)) (gridEntry b vs) :=
  grid_certificate b vs (grid_extent b vs)

theorem grid_algorithm :
    ∃ u : Word → Word, PolyTime u ∧ ∀ (b : ℕ) (vs : List V),
      ∃ q : Fin vs.length → V,
        u (gridInput b vs) = pack vcode ((List.finRange vs.length).map q) ∧
        Grid.Robust b (gridInput b vs).length (Grid.costs b vs.length)
          (fun i => lift (vs.get i)) q := by
  obtain ⟨u,t,h⟩ := grid_program
  exact ⟨u,t,fun b vs => ⟨gridEntry b vs,h b vs,grid_output b vs⟩⟩

theorem grid_geometry (b : ℕ) (vs : List V) {a b' c d x : Fin vs.length}
    (t : Four.distinct (x,a,b',c)) (u : Four.distinct (x,a,b',d)) :
    let m := (gridInput b vs).length+3
    let p := Grid.costs b vs.length
    let q := gridEntry b vs
    Quant.Geometry (6*m+6*p) m
      (lift (q a)) (lift (q b')) (lift (q c)) (lift (q d)) (lift (q x)) :=
  (grid_output b vs).geometry t u

theorem grid_close (b : ℕ) (vs : List V) (f : Fin vs.length → R) {δ : ℝ}
    (h : ∀ i, dist (lift (vs.get i)) (f i) ≤ δ) (i : Fin vs.length) :
    dist (lift (gridEntry b vs i)) (f i) < step b + δ :=
  lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add_of_lt_of_le ((grid_output b vs).close i) (h i))

#print axioms grid_algorithm
#print axioms grid_geometry
#print axioms grid_close

end PairedInteger


