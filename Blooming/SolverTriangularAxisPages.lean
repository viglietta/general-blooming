import SolverTriangularCollect
import SolverTriangularAxisGuard
import SolverTriangularScope

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity
open BoxCut (Site)
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n : X → ℕ}
    {M N : Site n → ℕ} {q : ∀ a : Site n, Fin (n a.1) → Polar.Table}

theorem pages (hn : Space s (fun x => ones (n x)))
    (hM : Short (Polar.request s n) M) (hN : Short (Polar.request s n) N)
    (hq : Param.AxisAccess (Polar.request s n) q) :
    ∃ m : ∀ x, Menu.Book (n x), Menu.Pages s m ∧
      ∀ x i z y, (m x i).Root z y ↔
        ∃ k : Fin (n x), ∃ lt : k.val < i.val,
          (menu lt (M ⟨x,k⟩) (N ⟨x,k⟩) (q ⟨x,k⟩ i)).Root z y := by
  let d : Site n → ℕ := fun a => n a.1
  let file := Polar.request s n
  let sub := Polar.request file d
  let child (p : Site d) : Site n := ⟨p.1.1,p.2⟩
  let m (a : Site n) (k : Fin (d a)) :=
    earlier a.2.val k.val (M ⟨a.1,k⟩) (N ⟨a.1,k⟩) (q ⟨a.1,k⟩ a.2)
  have base : Space file (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  have id' : Space sub (fun a => pairWords (file a.1) (ones a.2.val)) := Space.id _
  have childSpace : Space sub (fun p => file (child p)) :=
    (base.fstField.lift Sigma.fst id'.fstField).pair id'.sndField
  have index := Short.ofUnary (base.sndField.lift Sigma.fst id'.fstField)
  have rows : Walk.Entries sub (fun p => q (child p) p.1.2) :=
    hq child (fun p => p.1.2) childSpace index
  have read := earlier_read (c:=fun p => q (child p) p.1.2)
    index id'.sndField (hM.lift child childSpace) (hN.lift child childSpace) rows
  obtain ⟨m',fast,ok⟩ := Menu.collect (n:=d) (i:=fun a => a.2.val) (m:=m)
    (hn.lift Sigma.fst base.fstField) (fun a => Nat.zero_lt_of_lt a.2.isLt) read
  refine ⟨fun x i => m' ⟨x,i⟩,fast,fun x i z y => ?_⟩
  exact (ok ⟨x,i⟩ z y).trans (exists_congr (fun _ => earlier_root))

#print axioms pages
end
end Bridge.Workspace.Triangular.LocalAxis
