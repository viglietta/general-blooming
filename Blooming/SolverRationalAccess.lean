import SolverRationalGrid

namespace FiniteDrawing.FiniteZero.Thom.Rational
open LeanCanny LeanCanny.ETR Finset Bridge.Workspace Complexity
noncomputable section

variable {X : Type} {s : X → Word} {t : X → Term} {M : X → ℕ}

theorem termSize (ht : Space s (fun x => (t x).toData.toBits)) :
    Short s (fun x => (t x).toData.size) :=
  (Short.wordLength ht).change fun _ => Data.length_toBits _

theorem cap_space (ht : Space s (fun x => (t x).toData.toBits)) (hm : Short s M) :
    Short s (fun x => cap (t x) (M x)) :=
  ((termSize ht).mul hm).add (((Short.const s 2).mul (termSize ht)).mul hm)

theorem clear_space (ht : Space s (fun x => (t x).toData.toBits))
    {w : X → ℕ → ℕ → ℤ} (hw : Walk.Entries s w)
    {z : X → ℕ → ℤ} (hz : IntFamily s z) {d : X → ℤ} (hd : ExactInt s d) :
    ExactInt s (fun x => cleared (t x) (w x) (z x) (d x)) := by
  let n (x : X) := (t x).toData.size
  have hn : Short s n := termSize ht
  have table : Walk.Entries s (fun x => Grid.coeff (n x) (w x)) :=
    Grid.coeff_space (w:=w) hn hw
  let V (x : X) (u : ℕ) := (t x).eval (fun i => (u:ℤ) * z x i)
  have hv : IntFamily s V := by
    intro Y b x u hx hu
    have coords : IntFamily b (fun y i => (u y:ℤ) * z (x y) i) := by
      intro Z c y i hy hi
      exact (hu.lift y hy).exactInt.mul (hz (x ∘ y) (hx.lift y hy) hi)
    exact ReadTerm.term_space (p:=fun y => t (x y)) (z:=fun y i => (u y:ℤ) * z (x y) i)
      (ht.lift x hx) coords
  let W (x : X) (j : ℕ) := ∑ u ∈ range (n x+1), V x u * Grid.coeff (n x) (w x) j u
  have terms : IntFamily s (fun x j => W x j * (d x)^(2*n x-j)) := by
    intro Y b x j hx hj
    have row : IntFamily b (fun y u =>
        V (x y) u * Grid.coeff (n (x y)) (w (x y)) (j y) u) := by
      intro Z c y u hy hu
      have ctx := hx.lift y hy
      exact (hv (x ∘ y) ctx hu).mul (table (x ∘ y) ctx (hj.lift y hy) hu)
    have len := hn.lift x hx
    exact (row.sum len.succ).mul ((hd.lift x hx).pow (((Short.const b 2).mul len).sub hj))
  apply (terms.sum hn.succ).change
  intro x
  simp only [cleared,Int.cast_id,n,V,W]

variable {N : X → ℕ → Poly} {D : X → Poly}

theorem compose (ht : Space s (fun x => (t x).toData.toBits))
    (hn : PolyFamily s N) (hd : PolyAccess s D) (hm : Short s M)
    (bn : ∀ x i, natDegree (N x i) ≤ M x) (bd : ∀ x, natDegree (D x) ≤ M x) :
    ∃ Q : X → Poly, PolyAccess s Q ∧ (∀ x, natDegree (Q x) ≤ cap (t x) (M x)) ∧
      ∀ x a, (D x).eval a ≠ 0 → signed ((Q x).eval a) =
        signed ((t x).eval (fun i => (N x i).eval a / (D x).eval a)) := by
  obtain ⟨w,hw,spec⟩ := Grid.family (termSize ht)
  obtain ⟨z,hz,ez⟩ := hn.entries
  obtain ⟨c,hc,ec⟩ := hd
  let F (x : X) (a : ℝ) :=
    cleared (t x) (w x) (fun i => (N x i).eval a) ((D x).eval a)
  have hf (x : X) : Bounded (cap (t x) (M x)) (F x) :=
    bounded_clear (t x) (w x) (z:=fun i a => (N x i).eval a) (d:=fun a => (D x).eval a)
      (fun i => ⟨N x i,bn x i,fun _ => rfl⟩) ⟨D x,bd x,fun _ => rfl⟩
  let V (x : X) (u : ℕ) :=
    cleared (t x) (w x) (fun i => atNat (z x i) (M x) u) (atNat (c x) (M x) u)
  have hv : IntFamily s V := by
    intro Y b x u hx hu
    have table : Walk.Entries b (fun y => w (x y)) := by
      intro Z e y j i hy hj hi
      exact hw (x ∘ y) (hx.lift y hy) hj hi
    have coords : IntFamily b (fun y i => atNat (z (x y) i) (M (x y)) (u y)) := by
      intro Z e y i hy hi
      have pair := hx.lift y hy
      have row : IntFamily e (fun a => z (x (y a)) (i a)) := by
        intro U v a j ha hj
        exact hz ((x ∘ y) ∘ a) (pair.lift a ha) (hi.lift a ha) hj
      exact atNat_space (c:=fun a => z (x (y a)) (i a)) row (hm.lift (x ∘ y) pair) (hu.lift y hy)
    have den := atNat_space (c:=fun y => c (x y)) (hc.lift x hx) (hm.lift x hx) hu
    exact clear_space (t:=fun y => t (x y)) (w:=fun y => w (x y))
      (z:=fun y i => atNat (z (x y) i) (M (x y)) (u y)) (ht.lift x hx) table coords den
  have ev (x : X) (u : ℕ) : (V x u : ℝ) = F x u := by
    unfold V F
    rw [clear_cast,atNat_real (bd x) (ec x)]
    simp only [fun i => atNat_real (bn x i) (ez x i)]
  obtain ⟨Q,hq,dq,eq⟩ := interpolate_access (v:=V) (cap_space ht hm) hf hv ev
  refine ⟨Q,hq,dq,fun x a ha => ?_⟩
  exact (eq x a).trans (clear_sign (t x) (spec x) (fun i => (N x i).eval a) ha)

#print axioms clear_space
#print axioms compose
end
end FiniteDrawing.FiniteZero.Thom.Rational
