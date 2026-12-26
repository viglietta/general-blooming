import Table

namespace FreeNet
noncomputable section
open SaddleMount
variable {E V : Type}

def bundle (l : L E → ℝ) (k : R V → ℝ) : State E V :=
  ((fun i => l (.x i), fun j => k (.b j)), fun a => match a with
    | .s => l .s | .t => l .t | .u => l .u | .v => l .v | .w => l .w
    | .g => k .g | .p => k .p | .q => k .q)

theorem bundle_L (x : L E → ℝ) (y : R V → ℝ) (l : L E) :
    readL (bundle x y) l = x l := by cases l <;> rfl
theorem bundle_R (x : L E → ℝ) (y : R V → ℝ) (k : R V) :
    readR (bundle x y) k = y k := by cases k <;> rfl

theorem bundle_near {r : State E V} {x : L E → ℝ} {y : R V → ℝ}
    (hx : ∀ l, |readL r l - x l| ≤ 1/2) (hy : ∀ k, |readR r k - y k| ≤ 1/2) :
    Near r (bundle x y) := by
  refine ⟨fun i => hx (.x i),fun j => hy (.b j),?_⟩
  intro k
  cases k
  · exact hx .s
  · exact hx .t
  · exact hx .u
  · exact hx .v
  · exact hx .w
  · exact hy .g
  · exact hy .p
  · exact hy .q

theorem pair_bounds {r : State E V} {z : ℝ} (h : ∀ i, |r.1.1 i| ≤ z)
    (b : ∀ j, |r.1.2 j| ≤ z) (a : ∀ k, |r.2 k| ≤ z) (l : L E) (k : R V) :
    |readL r l| ≤ z ∧ |readR r k| ≤ z := by
  constructor
  · cases l <;> first | exact h _ | exact a _
  · cases k <;> first | exact b _ | exact a _

theorem snap {I : Band} {x : ℝ} (h : I.dist 1 x < 1/2) :
    ∃ y, I.Contains y ∧ |x-y| ≤ 1/2 := by
  simp only [Band.dist,max_lt_iff,one_mul] at h
  refine ⟨max I.lo (min I.hi x), ?_⟩
  have := I.ordered
  unfold Band.Contains
  rw [abs_le]
  grind

namespace Network
variable (G : Network E V)

theorem margin {j₀ : V} {r : State E V} (hs : ∀ j, (G.gate j).simple)
    (hr : r ∈ G.clear j₀) {l : L E} {k : R V} {A B : Band}
    (e : G.rect j₀ l k = some (A,B)) :
    1/2 ≤ max (A.dist 1 (readL r l)) (B.dist 1 (readR r k)) := by
  classical
  by_contra! fail
  obtain ⟨x,ax,hx⟩ := snap (max_lt_iff.mp fail).1
  obtain ⟨y,by',hy⟩ := snap (max_lt_iff.mp fail).2
  let f := fun i => if i = l then x else readL r i
  let g := fun j => if j = k then y else readR r j
  have hn : Near r (bundle f g) := by
    apply bundle_near
    · intro i
      by_cases h : i = l
      · simpa [f,h] using hx
      · norm_num [f,h]
    · intro j
      by_cases h : j = k
      · simpa [g,h] using hy
      · norm_num [g,h]
  have m := (G.read_table j₀ _ hs).mpr (hr.2 _ hn) l k
  rw [bundle_L,bundle_R] at m
  exact m A B e (by simpa [f]) (by simpa [g])

end Network
end
end FreeNet
