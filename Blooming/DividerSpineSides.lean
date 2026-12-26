import DividerSpineIncidence

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open scoped Classical
open DividerTree (Support)
variable {q : ℕ} {C D : Chain} {u v : ℝ} {p : Support q} {k i j : ℕ}

theorem connector_near (hi : i < C.n) (h : C.Connector i (-C.T*v) u) : v ≤ 1 := by
  have a := ((sub_le_sub_right (center_strict.monotone (Nat.zero_le i)) (C.w/2)).trans
    (C.lo_lt_hi i).le).trans h.1.1
  change C.lo 0 ≤ u at a
  have l := C.wing_end (C.join_wing hi h)
  have e := C.join_box hi (by linarith [C.start_box] : -2 ≤ u) (by linarith [C.last_bounds])
  have := C.narrow_side (h.2.symm ▸ e.1)
  linarith

theorem connector_sign (hi : i < C.n) (hj : j < C.n)
    (h : C.Connector i (-C.T*v) u) :
    (i < j → -C.T*v < C.cut j u) ∧ (j < i → C.cut j u < -C.T*v) := by
  constructor
  · intro e
    have a := h.1.2.trans (sub_le_sub_right (center_strict.monotone e) _)
    exact ((C.join_wing hi h).1.1 _ hj.le).trans_lt
      (C.before_cut hj (a.trans (C.lo_lt_hi j).le))
  · intro e
    have b := (C.mid_lt_lo hj.le).trans_le (sub_le_sub_right (center_strict.monotone e) _)
    have m := b.trans ((C.lo_lt_hi i).trans_le h.1.1)
    have a := C.cut_interior hj m (C.wing_end (C.join_wing hi h))
    rw [h.2]
    exact a.2 _ hi

namespace Cuts
variable (A : Cuts C q)

theorem seam_layer {a : Fin q} (h : C.side u v) (hp : A.layer k u v)
    (hk : k ≤ q) (e : A.gap a u v = 0) : k = a.val ∨ k = a.val+1 := by
  have y := A.seam h e
  rcases lt_trichotomy k a.val with b|b|b
  · obtain ⟨j,jl,jr,_⟩ := A.two_layers h hp y.2 (by omega) a.isLt
    omega
  · exact .inl b
  · obtain ⟨j,jl,jr,_⟩ := A.two_layers h y.1 hp b hk
    omega

theorem connector_layer (hi : i < C.n) (hp : A.layer k u v) (hk : k ≤ q)
    (h : C.Connector i (-C.T*v) u) :
    (∀ a : Fin q, a.val < k ↔ A.mark a < i) ∨
      (∃ a : Fin q, k = a.val+1 ∧ A.mark a = i) := by
  have f (a : Fin q) (ha : a.val < k) : A.mark a ≤ i := by
    by_contra! g
    exact ((connector_sign hi (A.within a) h).1 g).not_ge (sub_nonneg.mp (hp.1 a ha))
  by_cases he : ∃ a : Fin q, a.val < k ∧ A.mark a = i
  · obtain ⟨a,ha,hg⟩ := he
    right
    refine ⟨a,?_,hg⟩
    by_contra! ne
    let b : Fin q := ⟨a.val+1,by omega⟩
    have s := A.sorted (show a < b from Nat.lt_succ_self _)
    have v := f b (by change a.val+1 < k; omega)
    omega
  · left
    intro a
    constructor
    · intro e
      exact lt_of_le_of_ne (f a e) (fun z => he ⟨a,e,z⟩)
    · intro m
      exact lt_of_not_ge fun n =>
        ((connector_sign hi (A.within a) h).2 m).not_ge (sub_nonpos.mp (hp.2 a n))

end Cuts

inductive Facet where
  | rail (s : Bool) (i : ℕ)
  | join (s : Bool) (i : ℕ)
  | rim (s : Bool)
  | cut (s : Bool) (i : ℕ)
  | bridge
  | long
deriving DecidableEq

variable (A : Cuts C q) (B : Cuts D q)

def Active (u v : ℝ) : Facet → Prop
  | .rail false i => i ≤ C.n ∧ -C.T*v = C.rail i u
  | .rail true i => i ≤ D.n ∧ -D.T*u = D.rail i v
  | .join false i => i < C.n ∧ -C.T*v = C.join i u
  | .join true i => i < D.n ∧ -D.T*u = D.join i v
  | .rim false => -C.T*v = C.rim u
  | .rim true => -D.T*u = D.rim v
  | .cut false i => ∃ a : Fin q, i = a.val ∧ A.gap a u v = 0
  | .cut true i => ∃ a : Fin q, i = a.val ∧ B.gap a v u = 0
  | .bridge => u+v = 17/10
  | .long => C.long D u v = 0

def extras : Support q → Finset Facet
  | none => {.rim false,.rim true,.cut false 0,.cut true 0,.bridge,.long}
  | some (false,i) => {.rim false,.cut false i.val,.cut false (i.val+1),.join false (A.mark i)}
  | some (true,i) => {.rim true,.cut true i.val,.cut true (i.val+1),.join true (B.mark i)}

theorem extras_hub : (extras A B none).card ≤ 6 := by
  simp only [extras]
  decide

theorem extras_count (s : Bool) (a : Fin q) : (extras A B (some (s,a))).card ≤ 4 := by
  cases s <;> simp only [extras] <;>
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))

end FreeNet.Distributed.DividerSpine
