import SourceRows

noncomputable section
namespace FreeNet.Source
open SingleCut.Marked

variable {E J : Type} (F : J → Row E)

def assemble (x : E → Bool) (w : J → Port → Bool) : Bits E J → Bool
  | .inl i => x i
  | .inr (j,p) => w j p

def cert (x : E → Bool) (t : J → Tag) := assemble x (fun j => witness (t j))

def supports (x : E → Bool) (t : J → Tag) := ∀ j, accepts (F j) x (t j)

theorem cert_legal {x : E → Bool} {t : J → Tag} (ht : supports F x t) :
    (machine F).legal (cert x t) :=
  (legal _ _).mpr fun j => witness_ok (ht j)

theorem read_step {u v : Bits E J → Bool} (h : SingleCut.Flip (machine F).legal u v) :
    Path (satisfies F) (data u) (data v) := by
  obtain ⟨hu,hv,i,hi,eq⟩ := h
  cases i with
  | inl i =>
    exact .single ⟨project F hu,project F hv,i,hi,fun j hj => eq (.inl j) (by simpa using hj)⟩
  | inr i =>
    have e : data u = data v := funext fun j => eq (.inl j) (by simp)
    rw [e]
    exact .refl _

theorem read_path {u v : Bits E J → Bool} (h : Path (machine F).legal u v) :
    Path (satisfies F) (data u) (data v) :=
  SingleCut.Reach.lift data (fun e => read_step F e) h

section
variable [DecidableEq J] (x : E → Bool) (t : J → Tag) (j : J)
open Function

def put (q : Port → Bool) : Bits E J → Bool :=
  assemble x (update (fun k => witness (t k)) j q)

theorem put_here (p : Port) (q : Port → Bool) : put x t j q (pin j p) = q p := by
  simp [put,assemble,pin]

theorem put_away {k : J} (hk : k ≠ j) (p : Port) (q : Port → Bool) :
    put x t j q (pin k p) = witness (t k) p := by
  simp [put,assemble,pin,hk]

theorem put_legal (ht : supports F x t) {q : Port → Bool}
    (hq : Ok (accepts (F j) x) q) : (machine F).legal (put x t j q) := by
  apply (legal F _).mpr
  intro k
  by_cases eq : k = j
  · subst k
    have e : block (put x t j q) j = q := funext fun p => put_here x t j p q
    rw [e]
    exact hq
  have e : block (put x t j q) k = witness (t k) := funext fun p => put_away x t j eq p q
  rw [e]
  exact witness_ok (ht k)

theorem put_step (ht : supports F x t) {p q : Port → Bool}
    (h : SingleCut.Flip (Ok (accepts (F j) x)) p q) :
    Path (machine F).legal (put x t j p) (put x t j q) := by
  obtain ⟨hp,hq,i,hi,eq⟩ := h
  refine .single ⟨put_legal F x t j ht hp, put_legal F x t j ht hq, pin j i,?_,?_⟩
  · rw [put_here,put_here]
    exact hi
  rintro (v|⟨k,o⟩) hne
  · rfl
  change put x t j p (pin k o) = put x t j q (pin k o)
  by_cases e : k = j
  · subst k
    rw [put_here,put_here]
    exact eq o (by rintro rfl; exact hne rfl)
  rw [put_away x t j e,put_away x t j e]

theorem change_one (ht : supports F x t) {u : Tag} (hu : accepts (F j) x u) :
    Path (machine F).legal (cert x t) (cert x (update t j u)) := by
  have h := SingleCut.Reach.lift (put x t j) (fun e => put_step F x t j ht e)
    (exchange (ht j) hu)
  have eq (val : Tag) : put x t j (witness val) = cert x (update t j val) := by
    funext v
    rcases v with i|⟨k,p⟩
    · rfl
    by_cases e : k = j
    · subst k
      simp [put,cert,assemble]
    simp [put,cert,assemble,e]
  rw [eq,eq,update_eq_self] at h
  exact h
end

theorem reroute [Finite J] (x : E → Bool) {t u : J → Tag}
    (ht : supports F x t) (hu : supports F x u) :
    Path (machine F).legal (cert x t) (cert x u) := by
  classical
  let _ := Fintype.ofFinite J
  have aux : ∀ (s : Finset J) (a : J → Tag), supports F x a →
      (∀ j, j ∉ s → a j = u j) →
      Path (machine F).legal (cert x a) (cert x u) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a _ e
      have h : a = u := funext fun j => e j (Finset.notMem_empty j)
      rw [h]
      exact .refl _
    | @insert j s _ ih =>
      intro a ha e
      refine (change_one F x a j ha (hu j)).trans (ih _ ?_ ?_)
      · intro k
        by_cases h : k = j
        · subst k
          simpa using hu j
        simpa [Function.update_of_ne h] using ha k
      · intro k hk
        by_cases h : k = j
        · subst k; simp
        rw [Function.update_of_ne h]
        exact e k (by simp [h,hk])
  exact aux Finset.univ t ht (by simp)

open Classical in
def choice (x : E → Bool) (j : J) : Tag :=
  if accepts (F j) x .a then .a else if accepts (F j) x .b then .b else .c

theorem choose_ok {x : E → Bool} (h : satisfies F x) :
    supports F x (choice F x) := by
  intro j
  obtain ⟨i,hi⟩ := (accepts_iff _ _).mpr (h j)
  unfold choice
  split
  · assumption
  split
  · assumption
  cases i <;> first | assumption | contradiction

def encode (x : E → Bool) := cert x (choice F x)

theorem encode_ok {x : E → Bool} (h : satisfies F x) :
    (machine F).legal (encode F x) := cert_legal F (choose_ok F h)

theorem step [Finite J] {x y : E → Bool} (h : SingleCut.Flip (satisfies F) x y) :
    Path (machine F).legal (encode F x) (encode F y) := by
  choose u hu using shared F h
  have hx : supports F x u := fun j => (hu j).1
  have hy : supports F y u := fun j => (hu j).2
  refine (reroute F x (choose_ok F h.1) hx).trans
    (.step ?_ (reroute F y hy (choose_ok F h.2.1)))
  obtain ⟨_,_,i,diff,eq⟩ := h
  refine ⟨cert_legal F hx,cert_legal F hy,.inl i,diff,?_⟩
  rintro (v|v) he
  · exact eq v (by simpa using he)
  · rfl

theorem iff_path [Finite J] {x y : E → Bool} :
    Path (machine F).legal (encode F x) (encode F y) ↔ Path (satisfies F) x y :=
  ⟨fun h => read_path F h,SingleCut.Reach.lift _ (fun e => step F e)⟩

end FreeNet.Source
