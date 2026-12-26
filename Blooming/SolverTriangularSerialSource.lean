import SolverTriangularSerialSelect

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

open ConvexUnfolding.SectionE.RegisteredPairMaps
open Source Source.Wire SingleCut Bridge

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, Instance (n x)}

theorem variableCount (h : Computes s (fun x => NCLWord.encode (I x))) : Count s n := by
  apply (h.map (repeat_poly true firstWord_polyTime)).change
  intro x
  rw [first_spec,List.length_ofFn]
  rfl

theorem clauses (h : Computes s (fun x => NCLWord.encode (I x))) :
    Listed s (fun x => Marked.Clauses (I x)) := by
  apply Listed.fin
  apply (h.map Wire.count_poly).change
  intro x
  rw [clausesCount,cnf_spec,Bridge.Emit.rows,size_spec,List.length_map]

theorem edges (h : Computes s (fun x => NCLWord.encode (I x))) :
    Listed s (fun x => Marked.Edges (I x)) :=
  ((Listed.fin (variableCount h)).sum (Listed.bool s)).sum ((clauses h).prod (Listed.port s))

theorem gates (h : Computes s (fun x => NCLWord.encode (I x))) :
    Listed s (fun x => Marked.Gates (I x)) := (clauses h).prod (Listed.test s)

theorem edge_code {m : ℕ} (K : Instance m) (i : Marked.Edges K) :
    code i = edgeKey K i := by
  rcases i with (i|⟨j,p⟩)
  · cases i <;> rfl
  · cases p <;> rfl

private theorem dataCode {m} (K : Instance m) (i : Var m) :
    writeData (pairWords (NCLWord.encode K) (code i)) = startWord K (.inl i) := by
  rw [show code i = Bridge.Emit.key i by cases i <;> rfl]
  exact data_spec K i

theorem original (h : Computes s (fun x => NCLWord.encode (I x)))
    {i : ∀ x, Marked.Edges (I x)} (a : Computes s (fun x => code (i x))) :
    Computes s (fun x => [Marked.start (I x) (i x)]) := by
  have b : Computes s (fun x => startWord (I x) (i x)) := by
    apply readSum (A:=fun x => Var (n x)) (B:=fun x => Marked.Clauses (I x) × Port)
      (v:=i) a (fun x => startWord (I x))
    · have t := (h.weaken (labels (fun x => Var (n x)))).pair
        (Computes.inner s (labels (fun x => Var (n x))))
      apply (t.map data_poly).change
      rintro ⟨x,j⟩
      exact dataCode (I x) j
    · let C := fun x => Marked.Clauses (I x) × Port
      have u : Computes (Computes.extend s (labels C))
          (fun y => pairWords (ones y.2.1.val) (code y.2.2)) := Computes.inner s (labels C)
      have t := (h.weaken (labels C)).pair u.fst
      exact dispatch (s:=Computes.extend s (labels C)) (i:=fun y => y.2.2) (Listed.port _) u.snd
        (fun y p => startWord (I y.1) (pin y.2.1 p)) (fun p =>
          (t.map (pin_poly p)).change fun y => pin_spec (I y.1) y.2.1 p)
  exact b.map (head_poly polyTime_id)

theorem record (h : Computes s (fun x => NCLWord.encode (I x)))
    {j : ∀ x, Marked.Gates (I x)} (a : Computes s (fun x => code (j x))) :
    Computes s (fun x => gateSpec (I x) (j x).1 (j x).2) := by
  have u : Computes s (fun x => pairWords (ones (j x).1.val) (code (j x).2)) := a
  exact dispatch (i:=fun x => (j x).2) (Listed.test s) u.snd
    (fun x t => gateSpec (I x) (j x).1 t)
    (fun t => ((h.pair u.fst).map (gate_poly t)).change fun x => gate_spec _ _ t)

#print axioms original
#print axioms record
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
