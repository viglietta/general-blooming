import SolverBandSearch

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep LeanCanny.ETR Set
open SectionTerms (locus onVector)
open SingleCut SourceSpace Complexity
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {r : X → Query}

structure Readable (s : X → Word) (r : X → Query) (d : ∀ x, SweepData (r x)) : Prop where
  width : Space s (fun x => ones (d x).w)
  params : Short s (fun x => (d x).M)
  coords : Short s (fun x => (d x).N)
  bound : Short s (fun x => (d x).D)
  cuts : PolyAccess s (fun x => (d x).q)
  axes : AxisAccess s (n:=fun x => (r x).n) (fun x => (d x).g)

theorem prepare {L : X → ℕ} {p : X → Poly}
    (hn : Space s (fun x => ones (r x).n))
    (hp : Space s (fun x => (r x).P.toData.toBits))
    (hh : Space s (fun x => (r x).h.toData.toBits))
    (hL : Short s L) (hr : PolyAccess s p)
    (ne : ∀ x, p x ≠ 0) (le : ∀ x, natDegree (p x) ≤ L x)
    (src : ∀ x, (p x).eval (onVector (r x).n (r x).h (r x).src) = 0)
    (dst : ∀ x, (p x).eval (onVector (r x).n (r x).h (r x).dst) = 0) :
    ∃ d, Readable s r d := by
  obtain ⟨M,N,D,q,g,hM,hN,hD,hq,hg,prop⟩ := pinned hn hp hh hL hr ne le
  obtain ⟨w,hw,fit⟩ := nodeWidth hn hN hD
  exact ⟨fun x => ⟨M x,N x,D x,q x,g x,(prop x).2.1,(prop x).1,
    (prop x).2.2 _ (src x),(prop x).2.2 _ (dst x),w x,(fit x).le⟩,
    hw,hM,hN,hD,hq,hg⟩

theorem Readable.path_space {d : ∀ x, SweepData (r x)} (data : Readable s r d)
    (e : Succinct.Edge) (cost : Succinct.Admissible e)
    (ok : ∀ x, ∀ i j : Bits (d x).w, e (s x) i.val j.val = true ↔ (d x).adjacent i j) :
    Space s (fun x => [decide (r x).path]) := by
  have src : Space s (fun x => (d x).source.val) := (Short.const s 0).field data.width
  have dst : Space s (fun x => (d x).target.val) := (Short.const s 1).field data.width
  apply (Succinct.search_space e cost (fun x => (d x).source) (fun x => (d x).target)
    (Space.id s) src dst).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  exact (d x).answer_iff e _ (ok x)

#print axioms prepare
#print axioms Readable.path_space

end
end Bridge.Workspace.Param
