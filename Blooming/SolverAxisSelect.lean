import SolverAxisLabel

namespace Bridge.Workspace.AxisLabel
open FiniteDrawing.FiniteZero Thom Complexity JetFamily
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {a : X → ℝ} {M N D i : X → ℕ}
    {g : X → Polar.Table} {p : X → Poly}

def Valid (M N : ℕ) (g : Polar.Table) (a : ℝ) (i : ℕ) :=
  occupied N (atLevel M g a) (Thom.modulus N (atLevel M g a)) i

def coord (M N : ℕ) (g : Polar.Table) (a : ℝ) (i : ℕ) :=
  rootAt N (atLevel M g a) i

theorem fromCover (A : LevelCode s a) (hM : Short s M) (hN : Short s N)
    (hg : Walk.Entries s g) (hp : PolyAccess s p) (hd : Short s D)
    (nz : ∀ x, p x ≠ 0) (dp : ∀ x, natDegree (p x) ≤ D x)
    (live : ∀ x, ∃ b ≤ N x, atLevel (M x) (g x) (a x) b ≠ 0)
    (covers : ∀ x y, Param.Bivariate (M x) (N x) (g x) (a x) y = 0 → (p x).eval y = 0)
    (hi : Short s i) :
    Space s (fun x => [decide (Valid (M x) (N x) (g x) (a x) (i x))]) ∧
    ∃ j, Short s j ∧ ∀ x, Valid (M x) (N x) (g x) (a x) (i x) →
      HasLabel (D x) (p x) (j x) (coord (M x) (N x) (g x) (a x) (i x)) := by
  let c x := slots (nz x) (dp x) (live x) (covers x)
  have h : Candidates.Reader s c := reader (g:=g) A hM hN hg hp hd nz dp live covers
  refine ⟨h.active_label hi,fun x => (c x).index (i x),h.index_space hi,?_⟩
  intro x ok
  obtain ⟨occ,eq⟩ := (c x).index_spec ok
  exact (hasLabel_iff (dp x) (nz x) _).mpr ⟨occ.1,eq.symm⟩

theorem effective (A : LevelCode s a) (hM : Short s M) (hN : Short s N)
    (hg : Walk.Entries s g) (live : ∀ x, ∃ b ≤ N x, atLevel (M x) (g x) (a x) b ≠ 0)
    (hi : Short s i) :
    Space s (fun x => [decide (Valid (M x) (N x) (g x) (a x) (i x))]) ∧
    ((∀ x, Valid (M x) (N x) (g x) (a x) (i x)) →
      Nonempty (LevelCode s (fun x => coord (M x) (N x) (g x) (a x) (i x)))) := by
  obtain ⟨hd,p,hp,h⟩ := Specialize.effective (g:=g) A.degree hM hN A.coeff A.nz A.bound hg
  have nz := fun x => (h x).1
  have dp := fun x => (h x).2.1
  have covers := fun x y => (h x).2.2 (a x) y (A.zero x) (live x)
  obtain ⟨test,j,hj,ok⟩ := fromCover (g:=g) A hM hN hg hp hd nz dp live covers hi
  exact ⟨test,fun yes => ⟨⟨p,_,j,hp,hd,hj,nz,dp,fun x => ok x (yes x)⟩⟩⟩

#print axioms effective
end
end Bridge.Workspace.AxisLabel
