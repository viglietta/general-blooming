import BitThickRear
import BitGridBudget
import PolygonRootSpace

namespace FreeNet.BitGrid
open SaddlePolygon SaddlePolygon.Boundary SaddleKin
noncomputable section

variable {E F : Type} [Fintype E] [Fintype F]

theorem root_spatial (j : (Root.poly E F).Vertex) :
    Vec (coordCost (count E F)) (Root.lift E F j.val) := by
  obtain ⟨hx,hy⟩ := root_height (Root.poly E F) j
  have r : Height (cost E F) (rho E F) := scalar
  have z := (Height.one.div (r.pow 3)).add ((r.pow 10).mul (hx.sub hy))
  exact ⟨hx.mono (by unfold coordCost moveCost cost; omega),
    hy.mono (by unfold coordCost moveCost cost; omega),
    z.mono (by unfold coordCost moveCost cost; omega)⟩

theorem blade_spatial (G : Network E F) (j₀ : F) (a : E → Bool)
    (i : Pin E F) (P : Outline (onLeaf G j₀ i)) (j : P.Vertex) :
    Vec (coordCost (count E F))
      (moved ((rig E F).angles (G.start a)) i j.val.1 j.val.2) := by
  obtain ⟨hx,hy⟩ := outline_height G j₀ i P j
  exact moved_height G a i hx hy

def frontCost (t : ℕ) := 20*coordCost t + 13

theorem front_normals {t : ℕ} {p q r : SaddleKin.V} (hp : Vec (coordCost t) p)
    (hq : Vec (coordCost t) q) (hr : Vec (coordCost t) r) :
    let e := sub q p
    let d := cross e (sub r p)
    Vec (frontCost t) p ∧ Vec (frontCost t) e ∧ Vec (frontCost t) d ∧
      Vec (frontCost t) (cross d e) := by
  have h := hq.sub hp
  have k := normal_bits hp hq hr
  unfold frontCost
  unfold normalCost at k
  exact ⟨hp.mono (by omega),h.mono (by omega),k.mono (by omega),(k.cross h).mono (by omega)⟩

theorem offset_choices {t : ℕ} {d : SaddleKin.V} (h : Vec (frontCost t) d)
    (hd : 0 < SaddleKin.sq d) :
    Nonempty (Offset t (frontCost t) d 20 true) ∧
    Nonempty (Offset t (frontCost t) d 10 true) ∧
    Nonempty (Offset t (frontCost t) d 10 false) :=
  ⟨Offset.construct _ h hd le_rfl _,Offset.construct _ h hd (by decide) _,
    Offset.construct _ h hd (by decide) _⟩

theorem rear_corner {t b c : ℕ} {d s j x : SaddleKin.V} {u v : ℝ}
    (a : Offset t b d 20 true) (hd : Vec b d) (hs : Vec b s) (hj : Vec b j)
    (hx : Vec b x) (hu : Height c u) (hv : Height c v)
    (ns : dot d s = 0) (nj : dot d j = 0) (h : gram s j ≠ 0) :
    ∃ w : SaddleKin.V, Vec (b+(scalarCost t b+b+intersectionCost b c+1)+1) (add x w) ∧
      ∀ p : ℝ, dot d (sm p w) = p*a.rhs ∧ dot s (sm p w) = p*u ∧ dot j (sm p w) = p*v := by
  have eq := intersect_ok h u v
  have z : dot d (intersect s j u v) = 0 := by
    simp only [intersect,dot_add,dot_scale,ns,nj,mul_zero,add_zero]
  have l : dot s a.displacement = 0 := by
    rw [dot_comm,Offset.displacement,dot_comm,dot_scale,dot_comm s,ns,mul_zero]
  have r : dot j a.displacement = 0 := by
    rw [Offset.displacement,dot_scale,dot_comm j,nj,mul_zero]
  refine ⟨add a.displacement (intersect s j u v),hx.add
    ((a.bits_vec hd).add (intersect_bits hs hj hu hv)),fun p => ?_⟩
  simp only [dot_scale,dot_add,eq.1,eq.2,z,l,r,Offset.rhs_eq,zero_add,add_zero,and_self]

end
end FreeNet.BitGrid

#print axioms FreeNet.BitGrid.rear_corner
#print axioms FreeNet.BitGrid.offset_choices
