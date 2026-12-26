import SolverRelayDecide
import SolverRelayBuild

namespace Bridge.Workspace.Relay.Tables
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set LeanCanny.ETR
open Triangular
open SectionTerms (locus)
open Emit (ones)
open scoped Classical
noncomputable section
variable {X : Type} {n : X → ℕ} {s : X → Word} {P : X → Term}
    {a b : ∀ x, Fin (n x) → ℝ}

theorem search (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits))
    (positive : ∀ x, 0 < n x) (comp : ∀ x, IsCompact (locus (n x) (P x)))
    (l : VectorRead s a) (r : VectorRead s b)
    (ha : ∀ x, a x ∈ locus (n x) (P x)) (hb : ∀ x, b x ∈ locus (n x) (P x))
    {T : Tables n} (read : Access s T) (ok : Correct T P a b) :
    Space s (fun x => [decide (JoinedIn (locus (n x) (P x)) (a x) (b x))]) := by
  obtain ⟨m,p,L,_,roots,inc⟩ := LocalAxis.saturation (q:=T.c) (extra:=T.book)
    hn positive read.M read.N read.c read.book
  let D : Data X := ⟨n,P,p,comp⟩
  let F : Profile D :=
    ⟨m,T.M,T.N,T.c,roots.nz,fun x => (inc x).2.1,fun x => (inc x).2.2⟩
  have eff : Profile.Effective s F := ⟨hp,read.M,read.N,read.c⟩
  have laws (t : Relay.Live D) : F.Local t := by
    have localData := ok.localData t.val.x (index t) (prior t.val)
    refine ⟨localData.live,localData.sample,?_⟩
    intro I op hold
    exact localData.bands I op (fun v hv e =>
      hold v hv ((inc _).1 (index t) (prior t.val) v e))
  obtain ⟨codes⟩ := CoordinateCodes.ofList roots hn
  let machine : Machine D s L := ⟨hn,codes⟩
  exact Profile.decide_points (z:=a) (w:=b) machine eff laws l r ha hb
    (fun x => (ok.first x).mono (inc x).1) (fun x => (ok.last x).mono (inc x).1)

#print axioms search
end
end Bridge.Workspace.Relay.Tables
