import BuildGrid
import KinematicAssembly

namespace FreeNet
noncomputable section
open SaddleKin
variable {E V : Type}

def num {X : Type} [Fintype X] (x : X) := (Fintype.equivFin X x).val + 1

theorem num_range {X : Type} [Fintype X] (x : X) :
    1 ≤ num x ∧ num x ≤ Fintype.card X :=
  ⟨Nat.succ_pos _, (Fintype.equivFin X x).isLt⟩

theorem num_gap {X : Type} [Fintype X] (x y : X) (hne : y ≠ x) :
    1 ≤ |(num x : ℝ) - num y| := by
  have ne : num y ≠ num x := by
    intro h
    exact hne ((Fintype.equivFin X).injective (Fin.ext (Nat.succ.inj h)))
  rcases lt_or_gt_of_ne ne with h|h
  · have h' : (num y : ℝ)+1 ≤ num x := by exact_mod_cast h
    linarith [le_abs_self ((num x : ℝ)-num y)]
  · have h' : (num x : ℝ)+1 ≤ num y := by exact_mod_cast h
    linarith [neg_le_abs ((num x : ℝ)-num y)]

theorem slope_strong {n : ℝ} (hn : 1000000 ≤ n)
    (d : Side) {i : ℕ} (hi : 1 ≤ i) (hi' : (i : ℝ) ≤ n) :
    0 ≤ (d.mount (powers hn)).A i ∧
      (d.mount (powers hn)).A i ≤ 2 * (1/n)^39 := by
  have hm := d.base_bound (powers hn)
  have ⟨h,h'⟩ := slope_bound (powers hn) hm hi hi'
  have k := (intercept_bound (powers hn) (by exact_mod_cast hi : (1:ℝ) ≤ i) hi' hm).2
  change (d.mount (powers hn)).I i ≤ 2*(i:ℝ) at k
  change n^40 * (d.mount (powers hn)).A i ≤ _ at h'
  have hn' : 0 < n := by linarith
  refine ⟨h,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos hn' 40)
  rw [show n^40 * (2 * (1/n)^39) = 2*n by field_simp]
  exact h'.trans (k.trans (by linarith))

def size (E V : Type) [Fintype E] [Fintype V] : ℝ :=
  1000000 * ((Fintype.card (L E) : ℝ) + Fintype.card (R V) + 1)

variable [Fintype E] [Fintype V]

theorem size_bounds (E V : Type) [Fintype E] [Fintype V] :
    1000000 ≤ size E V ∧ (Fintype.card (L E) : ℝ) + 1 ≤ size E V ∧
    (Fintype.card (R V) : ℝ) + 1 ≤ size E V := by
  unfold size
  have a : (0:ℝ) ≤ Fintype.card (L E) := by positivity
  have b : (0:ℝ) ≤ Fintype.card (R V) := by positivity
  constructor
  · linarith
  constructor <;> linarith

def paper (E V : Type) [Fintype E] [Fintype V] : Layout E V where
  r := 1 / size E V
  imax := Fintype.card (L E)
  jmax := Fintype.card (R V)
  row l := num l
  col k := num k
  A l := (Side.left.mount (powers (size_bounds E V).1)).A (num l)
  B k := (Side.right.mount (powers (size_bounds E V).1)).A (num k)
  small := by
    have := (size_bounds E V).1
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) this⟩
  im := by simpa using (size_bounds E V).2.1
  jm := by simpa using (size_bounds E V).2.2
  rows l := by exact_mod_cast num_range l
  cols k := by exact_mod_cast num_range k
  left := num_gap
  right := num_gap
  ha l := slope_strong (size_bounds E V).1 Side.left (num_range l).1
    (le_trans (by exact_mod_cast (num_range l).2 : (num l : ℝ) ≤ Fintype.card (L E))
      (by linarith [(size_bounds E V).2.1]))
  hb k := slope_strong (size_bounds E V).1 Side.right (num_range k).1
    (le_trans (by exact_mod_cast (num_range k).2 : (num k : ℝ) ≤ Fintype.card (R V))
      (by linarith [(size_bounds E V).2.2]))

theorem mounted_cores (G : Network E V) (j₀ : V) (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a) :
    let F := (paper E V).build G j₀
    (JoinedIn F.free (G.start a) Network.released ↔
       Relation.ReflTransGen (Flip G.legal) a (fun _ => true)) ∧
    (JoinedIn F.separated (G.start a) Network.released ↔
       Relation.ReflTransGen (Flip G.legal) a (fun _ => true)) := by
  have D := (paper E V).valid G j₀
  exact ⟨D.cores_iff hs hp ha _ D.outer (Set.Subset.refl _),
         D.cores_iff hs hp ha _ (Set.Subset.refl _) D.outer⟩

end
end FreeNet
