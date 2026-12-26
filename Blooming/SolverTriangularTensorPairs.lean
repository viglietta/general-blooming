import SolverTriangularTensorJet
import SolverTriangularTensorBatch

namespace Bridge.Workspace.Triangular.LocalAxis
open Rewrite (digits)
open FiniteDrawing.FiniteZero.Thom
noncomputable section

variable {k m M N : ℕ}

def Dguess (M N u : ℕ) := digits (M+N) u 1 % (N+1)

theorem guess_le (M N u : ℕ) : Dguess M N u ≤ N :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

def guessPair (k M : ℕ) (cap : N ≤ 2^m) (c : Polar.Table) (u : ℕ) :=
  pair k M cap c (digits (M+N) u 0) (guess_le M N u) (digits (M+N) u 2) (digits (M+N) u 3)

def pairMenu (k M : ℕ) (cap : N ≤ 2^m) (c : Polar.Table) :=
  Menu.batch (fun u => (guessPair k M cap c u).menu) ((M+N+1)^4)
    (Tensor.Frame.count 1 m) (Tensor.Frame.budget 1 m N (k*M+M)) (fun _ => le_rfl)

theorem pair_clear {cap : N ≤ 2^m} {c : Polar.Table} {z : Fin k → ℝ} {a : ℝ}
    (h : ¬ (pairMenu k M cap c).Root z a) (r l : ℕ)
    (hr : r ≤ d M N (axis M N c z)) (hl : l ≤ d M N (axis M N c z)) :
    ¬ (pair k M cap c (top M N c z) (d_le M N (axis M N c z)) r l).menu.Root z a := by
  let A := top M N c z
  let D := d M N (axis M N c z)
  have ca : A ≤ M := top_le _ _ _ _
  have cd : D ≤ N := d_le _ _ _
  have cr : r ≤ D := hr
  have cl : l ≤ D := hl
  let v (i : ℕ) := if i = 0 then A else if i = 1 then D else if i = 2 then r else l
  have bound (i : ℕ) (_ : i < 4) : v i < M+N+1 := by unfold v; split_ifs <;> omega
  let u := Radix.pack (M+N+1) 4 v
  have fit : u < (M+N+1)^4 := Radix.pack_lt _ _ _ (Nat.succ_pos _) bound
  have eq (i : ℕ) (hi : i < 4) : digits (M+N) u i = v i :=
    Radix.get_pack _ _ _ (Nat.succ_pos _) bound i hi
  have g : Dguess M N u = D :=
    (congrArg (· % (N+1)) (eq 1 (by decide))).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le cd))
  intro bad
  apply h
  unfold pairMenu
  refine (Menu.root_batch (M:=fun j => (guessPair k M cap c j).menu)
    (r:=(M+N+1)^4) (c:=Tensor.Frame.count 1 m) (d:=Tensor.Frame.budget 1 m N (k*M+M))
    (bound:=fun _ => le_rfl) (Tensor.Frame.count_pos 1 m) (fun _ => rfl)).mpr ⟨u,fit,?_⟩
  have a' : digits (M+N) u 0 = A := eq 0 (by decide)
  have b : digits (M+N) u 2 = r := eq 2 (by decide)
  have e : digits (M+N) u 3 = l := eq 3 (by decide)
  have transfer (D' : ℕ) (le : D' ≤ N) (same : D' = D) : (pair k M cap c A le r l).menu.Root z a := by
    subst D'
    exact bad
  rw [guessPair,a',b,e]
  exact transfer _ (guess_le M N u) g

theorem stable {cap : N ≤ 2^m} {c : Polar.Table} {z : Fin k → ℝ} {I : Set ℝ}
    (live : Live M N (axis M N c z)) (op : IsOpen I)
    (h : ∀ t ∈ I, ¬ (pairMenu k M cap c).Root z t) :
    Branch.Stable (d M N (axis M N c z)) (atLevel M (axis M N c z)) I := by
  refine ⟨op,fun j _ => (atLevel_cont _ _ j).continuousOn,?_,?_⟩
  · intro a ha
    exact pair_lead live (pair_clear (h a ha) _ _ (Nat.zero_le _) (Nat.zero_le _))
  · intro a ha r hr l hl
    exact pair_gap live hl r (pair_clear (h a ha) r l hr hl)

#print axioms stable
end
end Bridge.Workspace.Triangular.LocalAxis
