import SolverRelayAnchors

namespace Bridge.Workspace.Relay.Profile
open FiniteDrawing.FiniteZero Thom Sweep Set LeanCanny.ETR
open Triangular
open SectionTerms (locus onVector)
noncomputable section

private theorem through {n k M N : ℕ} {P h : Term} {le : k ≤ n} {z : Fin k → ℝ}
    {t : (Fin n → ℝ) → ℝ} {g : Fin n → LocalAxis.Rows} {a b v : ℝ}
    (eq : t = onVector n h) (live : ∀ i, LocalAxis.Live M N (g i))
    (stable : LocalAxis.Stable M N g (Ioo a b))
    (joint : LocalAxis.Joint le P h z M N g (Ioo a b))
    (reg : Regular (BoxCut.face (locus n P) le z) t (Ioo a b)) (hv : v ∈ Ioo a b)
    {x : Fin n → ℝ} (hx : x ∈ fiber (BoxCut.face (locus n P) le z) t v)
    (fit : LocalAxis.Fits M N g v x) :
    ∃ u : Track (BoxCut.face (locus n P) le z) t, u.lo = a ∧ u.hi = b ∧ u.σ v = x ∧
      ∀ l ∈ Ioo a b, LocalAxis.Fits M N g l (u.σ l) := by
  subst t
  exact LocalAxis.section_track live stable joint reg hv hx fit

variable {X : Type} {D : Data X} {a : Live D} {F : Profile D}
    {d : Sweeps D} {q : Poly}

theorem lift_sections (good : Good F.book a.val) (ok : F.Local a) (fine : F.Encloses a d)
    (eq : ∀ v, q.eval v = 0 ↔ admitted F.book a v) : Sections F.book d a q := by
  intro b x hx
  have clear := fun v hv e => b.val.clear v hv ((eq v).mpr e)
  obtain ⟨reg,stable,joint⟩ := ok.bands _ isOpen_Ioo clear
  obtain ⟨y,path,fit⟩ := ok.sample (Param.mid b) x hx
  obtain ⟨u,lo,hi,first,roots⟩ := through (P:=D.P a.val.x) (le:=a.val.le)
    (z:=prior a.val) (h:=a.val.query.h) (t:=height a) (height_eq a).symm
    ok.live stable joint reg (Param.mid_mem b) path.target_mem fit
  refine ⟨u,⟨lo,hi⟩,carry (u:=u) good ok.live fine ?_ ?_ ?_ ?_,?_⟩
  · rw [lo,hi]
    exact b.property
  · rw [lo,hi]
    exact roots
  · rw [lo]
    exact (eq _).mp b.val.lo_root
  · rw [hi]
    exact (eq _).mp b.val.hi_root
  · unfold part
    rw [first]
    exact joined_component path.symm

theorem chart (good : Good F.book a.val) (ok : F.Local a) (fine : F.Encloses a d) :
    Chart d (Good F.book) a := by
  obtain ⟨q,nz,eq,_,l,r⟩ := cuts good (F.nz _) (F.capture _)
  apply of_sections good (F.capture _) nz l r _ (lift_sections good ok fine eq)
  intro u v _ clear
  exact (ok.bands (Ioo u v) isOpen_Ioo (fun t ht e => clear t ht ((eq t).mpr e))).1

theorem complete (ok : ∀ b, F.Local b) (fine : ∀ b, F.Encloses b d)
    {u : Task D} (good : Good F.book u) : accepts d u = true :=
  solves (C:=Good F.book) (fun _ h => h.running) (fun _ h => h.last)
    (fun b h => chart h (ok b) (fine b)) _ good

#print axioms complete
end
end Bridge.Workspace.Relay.Profile
