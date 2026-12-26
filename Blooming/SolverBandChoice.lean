import SolverBandChoiceOrder
import SolverBandValidSpace

namespace Bridge.Workspace.BandChoice
open Complexity FiniteDrawing.FiniteZero Thom Param BandSample
open scoped Classical
noncomputable section
variable {X : Type} {s : X → Word} {q : X → Poly} {D i j : X → ℕ}

theorem bound_space (hq : PolyAccess s q) (hd : Short s D) (dp : ∀ x, natDegree (q x) ≤ D x) :
    Short s (fun x => bound (q x)) :=
  ((Short.const s 2).mul (hq.degree hd dp)).sub (Short.const s 1)

theorem endpoint_signs (hq : PolyAccess s q) (hd : Short s D)
    (dp : ∀ x, natDegree (q x) ≤ D x) (nz : ∀ x, q x ≠ 0)
    (v : ∀ x, {a | (q x).eval a = 0})
    (hi : Short s (fun x => (cutIndex (D x) (q x) (v x)).val)) :
    IntFamily s (fun x => signs (bound (q x)) (refinePoly (q x)).coeff (v x).val) := by
  intro Y u x k ctx hk
  have h := hq.cross_signs (access hq hd dp) hd (bound_space hq hd dp) dp
    (fun _ => refined_degree _) nz hi x ctx hk
  apply h.change
  intro y
  simp only [cutIndex_read (nz (x y)) (dp (x y))]

variable {b : ∀ x, Span (q x)}
theorem accept_space (hq : PolyAccess s q) (hd : Short s D)
    (dp : ∀ x, natDegree (q x) ≤ D x)
    (lo : Short s (fun x => (cutIndex (D x) (q x) ⟨(b x).val.lo,(b x).val.lo_root⟩).val))
    (hi : Short s (fun x => (cutIndex (D x) (q x) ⟨(b x).val.hi,(b x).val.hi_root⟩).val))
    (hj : Short s j) :
    Space s (fun x => [decide (accept (b x) (j x))]) := by
  have nz (x : X) := live (b x)
  have hr := access hq hd dp
  have hd' := bound_space hq hd dp
  have dr (x : X) := refined_degree (q x)
  have ne (x : X) := nonzero (nz x)
  have ok := hr.root_occupied hd' dr ne hj
  have jets : IntFamily s (fun x => signs (bound (q x)) (refinePoly (q x)).coeff
      (read (q x) (j x))) := hr.jet_signs hd' dr ne hj
  have r (x : X) := root_or_default (dr x) (j x)
  have left := signs_lt (a:=fun x => (b x).val.lo) (b:=fun x => read (q x) (j x))
    hd' dr ne (fun x => .inl (root (b x).val.lo_root)) r
    (endpoint_signs hq hd dp nz (fun x => ⟨_,(b x).val.lo_root⟩) lo) jets
  have right := signs_lt (a:=fun x => read (q x) (j x)) (b:=fun x => (b x).val.hi)
    hd' dr ne r (fun x => .inl (root (b x).val.hi_root)) jets
    (endpoint_signs hq hd dp nz (fun x => ⟨_,(b x).val.hi_root⟩) hi)
  apply (ok.andDecide (left.andDecide right)).change
  intro x
  simp only [List.cons.injEq,and_true,decide_eq_decide]
  exact Iff.rfl

theorem index_space (hq : PolyAccess s q) (hd : Short s D)
    (dp : ∀ x, natDegree (q x) ≤ D x)
    (lo : Short s (fun x => (cutIndex (D x) (q x) ⟨(b x).val.lo,(b x).val.lo_root⟩).val))
    (hi : Short s (fun x => (cutIndex (D x) (q x) ⟨(b x).val.hi,(b x).val.hi_root⟩).val)) :
    Short s (fun x => index (b x)) := by
  have width := width_space (bound_space hq hd dp)
  refine width.sub (IntFamily.last (d:=fun x => mark (b x)) ?_ width)
  intro Y u x k ctx hk
  have bit := accept_space (b:=fun y => b (x y)) (hq.lift x ctx) (hd.lift x ctx)
    (fun y => dp (x y)) (lo.lift x ctx) (hi.lift x ctx) ((width.lift x ctx).sub hk)
  apply (ExactInt.cond bit (ExactInt.const u 1) (ExactInt.const u 0)).change
  intro y
  simp [mark]

theorem valid_space (hq : PolyAccess s q) (hd : Short s D)
    (dp : ∀ x, natDegree (q x) ≤ D x) (hi : Short s i) (hj : Short s j)
    (valid : ∀ x, ValidBand (D x) (q x) (i x) (j x)) :
    Short s (fun x => index (valid x).span) :=
  index_space (b:=fun x => (valid x).span) hq hd dp
    (hi.change fun x => (valid x).fields.1.symm) (hj.change fun x => (valid x).fields.2.symm)

theorem effective (hq : PolyAccess s q) (hd : Short s D)
    (dp : ∀ x, natDegree (q x) ≤ D x)
    (lo : Short s (fun x => (cutIndex (D x) (q x) ⟨(b x).val.lo,(b x).val.lo_root⟩).val))
    (hi : Short s (fun x => (cutIndex (D x) (q x) ⟨(b x).val.hi,(b x).val.hi_root⟩).val)) :
    ∃ (p : X → Poly) (d k : X → ℕ), PolyAccess s p ∧ Short s d ∧
      (∀ x, natDegree (p x) ≤ d x) ∧ (∀ x, p x ≠ 0) ∧ Short s k ∧
      ∀ x, rootAt (d x) (p x).coeff (k x) = point (b x) :=
  ⟨_,_,_,access hq hd dp,bound_space hq hd dp,fun _ => refined_degree _,
    fun x => nonzero (live (b x)),index_space (b:=b) hq hd dp lo hi,fun _ => rfl⟩

#print axioms effective
#print axioms valid_space

end
end Bridge.Workspace.BandChoice
