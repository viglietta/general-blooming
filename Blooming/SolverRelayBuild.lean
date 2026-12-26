import SolverRelayTables

namespace Bridge.Workspace.Relay.Tables
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set LeanCanny.ETR
open Triangular
open Triangular.BoxCut (Site face)
open SectionTerms (locus)
open Emit (ones)
noncomputable section
variable {X : Type} {n : X → ℕ} {s : X → Word} {P : X → Term}
    {a b : ∀ x, Fin (n x) → ℝ}

theorem build (jet : JetLaws) (joint : JointLaws)
    (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits))
    (comp : ∀ x, IsCompact (locus (n x) (P x))) (l : VectorRead s a) (r : VectorRead s b) :
    ∃ T : Tables n, Access s T ∧ Correct T P a b := by
  have both : Space (Polar.request s n) (fun i => pairWords (s i.1) (ones i.2.val)) := Space.id _
  have dim := hn.lift Sigma.fst both.fstField
  have poly := hp.lift Sigma.fst both.fstField
  have num := both.sndField
  obtain ⟨M,N,hM,hN,c,hc,samp⟩ := LocalAxis.coordinate_cover (n:=fun i : Site n => n i.1)
    (k:=fun i => i.2.val) (P:=fun i => P i.1) dim poly (fun i => i.2.isLt) num
  obtain ⟨e,he,pin⟩ := Menu.endpoints (z:=a) (w:=b) hn l r
  obtain ⟨p,hp',reg⟩ := BoxCut.axis_pages (P:=P) hn hp
  obtain ⟨j,hj,stable⟩ := jet (n:=fun i : Site n => n i.1) (k:=fun i => i.2.val)
    (c:=c) dim num hM hN hc
  obtain ⟨u,hu,gap⟩ := joint (n:=fun i : Site n => n i.1) (k:=fun i => i.2.val)
    (P:=fun i => P i.1) (h:=fun i => .var i.2.val) (c:=c)
    (fun i => i.2.isLt.le) dim num poly num.variableTerm hM hN hc
  let menu := fun x (i : Fin (n x)) => ((e x i).union (p x i)).union
    ((j ⟨x,i⟩).union (u ⟨x,i⟩))
  let T : Tables n := ⟨M,N,c,menu⟩
  have read : Menu.Pages s menu :=
    Menu.Read.union (Menu.Read.union he hp') (Menu.Read.union hj hu)
  refine ⟨T,⟨hM,hN,hc,read⟩,⟨?_,?_,?_⟩⟩
  · intro x i
    exact Menu.root_union.mpr (.inl (Menu.root_union.mpr (.inl (pin x i _ i).1)))
  · intro x i
    exact Menu.root_union.mpr (.inl (Menu.root_union.mpr (.inl (pin x i _ i).2)))
  intro x i z
  have h := samp ⟨x,i⟩ z
  refine ⟨h.1,h.2,?_⟩
  intro I op clear
  refine ⟨reg x (comp x) i z I op ?_,stable ⟨x,i⟩ z h.1 I op ?_,gap ⟨x,i⟩ z h.1 I op ?_⟩
  · exact fun t ht e => clear t ht (Menu.root_union.mpr (.inl (Menu.root_union.mpr (.inr e))))
  · exact fun t ht e => clear t ht (Menu.root_union.mpr (.inr (Menu.root_union.mpr (.inl e))))
  · exact fun t ht e => clear t ht (Menu.root_union.mpr (.inr (Menu.root_union.mpr (.inr e))))

#print axioms build
end
end Bridge.Workspace.Relay.Tables
