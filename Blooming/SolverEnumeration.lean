import SolverPieces
import SolverEndpoint

namespace FiniteDrawing.Signs
open LeanCanny.ETR Set
open Bridge.SourceSpace (Bits decode)
open Bridge.Controller (value_field value_bound)

def wordEquiv (w : ℕ) : Fin (2^w) ≃ Bits w where
  toFun i := decode w i.val
  invFun i := ⟨Bridge.Controller.value i.val,by
    exact (value_bound i.val).trans_eq (congrArg (fun k => 2^k) i.property)⟩
  left_inv i := Fin.ext (value_field w i.val i.isLt)
  right_inv i := by
    apply Subtype.ext
    change Bridge.Controller.field w (Bridge.Controller.value i.val) = i.val
    exact (congrArg (fun k => Bridge.Controller.field k (Bridge.Controller.value i.val)) i.property.symm).trans
      (Bridge.Workspace.counter_roundtrip i.val).symm

theorem labels_exist {A : Type} {T : Set A} (fin : T.Finite) (w : ℕ) (bd : T.ncard ≤ 2^w) :
    ∃ e : T → Bits w, Function.Injective e := by
  classical
  let := fin.fintype
  rw [← Set.fintypeCard_eq_ncard] at bd
  let e := Fintype.equivFin T
  refine ⟨fun t => wordEquiv w (Fin.castLE bd (e t)),fun _ _ h => ?_⟩
  have a := congrArg Fin.val ((wordEquiv w).injective h)
  exact e.injective (Fin.ext a)

theorem enumeration {n : ℕ} {f : Formula} (hf : f.arity ≤ n) {T : Set (Lifted n f)}
    (fin : T.Finite) (sub : T ⊆ surface n f)
    (cov : ∀ a ∈ surface n f, ∃ x ∈ T, JoinedIn (surface n f) x a)
    (w : ℕ) (bd : T.ncard ≤ 2^w) :
    ∃ U : Bits w → Set (Fin n → ℝ), Pieces n f U (fun i j => incident (U i) (U j)) := by
  obtain ⟨e,inj⟩ := labels_exist fin w bd
  let U := fun i => {y | ∃ t : T,
    e t = i ∧ t.val.1 ∈ accepted n f ∧ y ∈ shadow n f t.val.1}
  refine ⟨U,?_,?_,fun _ _ => Iff.rfl⟩
  · intro y hy
    obtain ⟨x,hx,p⟩ := cov (lift n f y) (lift_mem hf y)
    refine ⟨e ⟨x,hx⟩,⟨x,hx⟩,rfl,(truth hf p).mpr hy,lift n f y,?_,rfl⟩
    change JoinedIn (surface n f) (lift n f x.1) (lift n f y)
    rwa [unique hf (sub hx)]
  · rintro i ⟨_,t,eq,a,_⟩
    refine ⟨t.val.1,a,Subset.antisymm ?_ ?_⟩
    · rintro y ⟨u,b,_,p⟩
      rwa [inj (b.trans eq.symm)] at p
    · exact fun _ h => ⟨t,eq,a,h⟩

#print axioms labels_exist
#print axioms enumeration
end FiniteDrawing.Signs
