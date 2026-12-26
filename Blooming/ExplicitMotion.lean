import ExplicitFile
import FiniteDrawingScale
import CoordAffine

noncomputable section
namespace ExplicitFile
open FiniteDrawing SaddleShell
open scoped Classical

def feasible {F : Type} (D : Data F) (r : ContactPolicy) (s : Bool) :=
  ∃ M : Motion D r, s = true → M.Strict

variable {F : Type} {D : Data F} {r : ContactPolicy} {s : Bool} {k : ℝ}

theorem strict_dilate (M : Motion D r) (h : k ≠ 0) (ok : M.Strict) :
    (dilate D M h).Strict := by
  intro d e P hp Q hq t ht pt
  rw [scale_shape] at hp hq
  obtain ⟨X,hx,rfl⟩ := hp
  obtain ⟨Y,hy,rfl⟩ := hq
  have cancel (x y : Point) : k • x = k • y ↔ x = y := by
    refine ⟨fun eq => ?_,congrArg (fun z : Point => k • z)⟩
    simpa only [inv_smul_smul₀ h] using congrArg (fun z : Point => k⁻¹ • z) eq
  simpa only [dilate,inv_smul_smul₀ h,cancel] using ok d e X hx Y hy t ht pt

theorem push (h : k ≠ 0) : feasible D r s → feasible (scale D k) r s := by
  rintro ⟨M,ok⟩
  exact ⟨dilate D M h,fun hs => strict_dilate M h (ok hs)⟩

theorem transport (h : k ≠ 0) : feasible (scale D k) r s ↔ feasible D r s := by
  refine ⟨fun a => ?_,push h⟩
  have b := push (inv_ne_zero h) a
  rwa [undo D h] at b

def unscaled (e : Entry) : Point × Point := (realVec 1 e.1,realVec 1 e.2)

def meshData (f : Mesh) : Data (Fin f.length) :=
  fun i => ((f.get i).map unscaled).toFinset

theorem same_rows {n m : ℕ} {A : Data (Fin n)} {B : Data (Fin m)}
    (h : n = m) (eq : ∀ i j, i.val = j.val → A i = B j) :
    feasible A r s ↔ feasible B r s := by
  subst m
  have e : A = B := funext fun i => eq i i rfl
  rw [e]

theorem scaled_row (f : Mesh) (i : Fin (make f).length) (j : Fin f.length)
    (h : i.val = j.val) :
    Binary.data (make f) i = scale (meshData f) (common f : ℝ) j := by
  have a := congrArg (fun l : List (List (Point × Point)) => l[i.val]?) (writer f).2.2.2
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some] at a
  rw [show f[i.val]? = f[j.val]? by rw [h],List.getElem?_eq_getElem j.isLt,Option.map_some,Option.some.injEq] at a
  simp only [Binary.data,Binary.row,List.get_eq_getElem,a,scale,meshData]
  ext p
  simp [List.mem_toFinset,Finset.mem_image,List.mem_map,unscaled,realVec,Prod.smul_def,
    smul_eq_mul]

theorem integer_iff (f : Mesh) (r : ContactPolicy) (s : Bool) :
    Occurrence.Affine.onWord r s (Binary.code (make f)) ↔ feasible (meshData f) r s := by
  have nz : (common f : ℝ) ≠ 0 := by exact_mod_cast (writer f).1.ne'
  rw [Occurrence.Affine.onWord_iff]
  have q : feasible (Binary.data (make f)) r s ↔ feasible (meshData f) r s :=
    (same_rows (by simp [make]) (scaled_row f)).trans (transport nz)
  constructor
  · rintro ⟨g,h,ok⟩
    obtain rfl := Binary.injective h
    exact q.mp ok
  · exact fun ok => ⟨make f,rfl,q.mpr ok⟩

#print axioms integer_iff
end ExplicitFile
