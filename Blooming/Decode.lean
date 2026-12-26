import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.Pi

namespace FreeNet

variable {E : Type*} {legal : (E → Bool) → Prop}

def Completes (x : E → ℝ) (a : E → Bool) : Prop :=
  ∀ i, (0 < x i → a i = true) ∧ (x i < 0 → a i = false)

def Flip (legal : (E → Bool) → Prop) (a b : E → Bool) : Prop :=
  legal a ∧ legal b ∧ ∃ i, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j

theorem cube [Finite E] {x : E → ℝ} {a b : E → Bool}
    (safe : ∀ u, Completes x u → legal u) (ha : Completes x a) (hb : Completes x b) :
    Relation.ReflTransGen (Flip legal) a b := by
  classical
  let _ := Fintype.ofFinite E
  have aux : ∀ (s : Finset E) (u : E → Bool), Completes x u →
      (∀ i, i ∉ s → u i = b i) → Relation.ReflTransGen (Flip legal) u b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u _ eq
      have e : u = b := funext fun i => eq i (Finset.notMem_empty i)
      rw [e]
    | @insert i s _ ih =>
      intro u hu eq
      let v : E → Bool := fun j => if j = i then b j else u j
      have hv : Completes x v := by
        intro j
        by_cases he : j = i
        · subst j
          simpa [v] using hb i
        · simpa [v, he] using hu j
      have rest : ∀ j, j ∉ s → v j = b j := by
        intro j hj
        by_cases he : j = i
        · simp [v, he]
        · simpa [v, he] using eq j (by simp [he, hj])
      have tail := ih v hv rest
      by_cases same : u i = b i
      · have e : u = v := by
          funext j
          by_cases he : j = i <;> simp [v, he, same]
        rw [e]
        exact tail
      · have step : Flip legal u v :=
          ⟨safe u hu, safe v hv, i, by simpa [v] using same,
            fun j hj => by simp [v, hj]⟩
        exact Relation.ReflTransGen.head step tail
  exact aux Finset.univ a ha (by simp)

variable {T : Type*} [TopologicalSpace T]

def covered (x : E → T → ℝ) (P : (E → Bool) → Prop) : Set T :=
  {t | ∃ a, P a ∧ Completes (fun i => x i t) a}

theorem closed_covered [Finite E] (x : E → T → ℝ) (hx : ∀ i, Continuous (x i))
    (P : (E → Bool) → Prop) : IsClosed (covered x P) := by
  classical
  let _ := Fintype.ofFinite E
  have eq : covered x P =
      ⋃ a : {a // P a}, {t | Completes (fun i => x i t) a.val} := by
    ext t
    constructor
    · rintro ⟨a, hp, hc⟩
      exact Set.mem_iUnion.mpr ⟨⟨a, hp⟩, hc⟩
    · intro h
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
      exact ⟨a.val, a.property, ha⟩
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro a
  have e : {t | Completes (fun i => x i t) a.val} =
      ⋂ i, {t | (0 < x i t → a.val i = true) ∧ (x i t < 0 → a.val i = false)} := by
    ext t
    simp [Completes]
  rw [e]
  apply isClosed_iInter
  intro i
  cases h : a.val i with
  | false => simpa [not_lt] using (isClosed_le (hx i) (continuous_const (y := (0 : ℝ))))
  | true => simpa [not_lt] using (isClosed_le (continuous_const (y := (0 : ℝ))) (hx i))

theorem decode_connected [Finite E] [PreconnectedSpace T] (x : E → T → ℝ)
    (hx : ∀ i, Continuous (x i))
    (safe : ∀ t u, Completes (fun i => x i t) u → legal u)
    (s t : T) {a b : E → Bool}
    (ha : Completes (fun i => x i s) a) (hb : Completes (fun i => x i t) b) :
    Relation.ReflTransGen (Flip legal) a b := by
  classical
  by_contra fail
  let P := Relation.ReflTransGen (Flip legal) a
  let Q : (E → Bool) → Prop := fun u => ¬ P u
  have cover : Set.univ ⊆ covered x P ∪ covered x Q := by
    intro r _
    let c : E → Bool := fun i => decide (0 < x i r)
    have hc : Completes (fun i => x i r) c := by
      intro i
      constructor
      · intro hp
        simp [c, hp]
      · intro hn
        simp [c, hn.not_gt]
    by_cases h : P c
    · exact Or.inl ⟨c, h, hc⟩
    · exact Or.inr ⟨c, h, hc⟩
  obtain ⟨r, _, ⟨u, hu, cu⟩, ⟨v, hv, cv⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_univ _ _
      (closed_covered x hx P) (closed_covered x hx Q) cover
      ⟨s, Set.mem_univ s, a, Relation.ReflTransGen.refl, ha⟩
      ⟨t, Set.mem_univ t, b, fail, hb⟩
  exact hv (Relation.ReflTransGen.trans hu (cube (safe r) cu cv))

theorem decode [Finite E] (x : E → ℝ → ℝ)
    (hx : ∀ i, ContinuousOn (x i) (Set.Icc 0 1))
    (safe : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u, Completes (fun i => x i t) u → legal u)
    {a b : E → Bool} (ha : Completes (fun i => x i 0) a)
    (hb : Completes (fun i => x i 1) b) :
    Relation.ReflTransGen (Flip legal) a b := by
  let _ : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact decode_connected (T := Set.Icc (0 : ℝ) 1) (fun i t => x i t.val)
    (fun i => continuousOn_iff_continuous_domRestrict.mp (hx i))
    (fun t => safe t.val t.property)
    ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩ ha hb

#print axioms FreeNet.decode

end FreeNet
