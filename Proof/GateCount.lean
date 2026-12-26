import GateCompare
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

variable {f : X → File}

variable {i j : ∀ x, Faces (f x)}

private def newcomers {m : ℕ} (D : Data (Fin m)) (i : Fin m) :=
  (corners D i).filter fun p => ∀ j, p ∈ corners D j → ¬ j.val < i.val

theorem sum_nodes {m : ℕ} (D : Data (Fin m)) :
    (nodes D).card = ∑ i, (newcomers D i).card := by
  have e : nodes D = Finset.univ.biUnion (newcomers D) := by
    ext p
    rw [nodes,Finset.mem_biUnion,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,_,h⟩
      let U := Finset.univ.filter (fun j => p ∈ corners D j)
      have w : U.Nonempty := ⟨i,by simp [U,h]⟩
      refine ⟨_,Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (U.min'_mem w)).2,?_⟩⟩
      intro j b
      exact Nat.not_lt.mpr (U.min'_le j (by simp [U,b]))
    rintro ⟨i,g,u⟩
    exact ⟨i,g,(Finset.mem_filter.mp u).1⟩
  rw [e,Finset.card_biUnion]
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro p a b
  obtain ⟨p₁,p₂⟩ := Finset.mem_filter.mp a
  obtain ⟨q₁,q₂⟩ := Finset.mem_filter.mp b
  have h := p₂ j q₁
  have t := q₂ i p₁
  omega

theorem nodesTest (h : FileRead s f) : Count s (fun x => (nodes (solid (f x))).card) := by
  simp_rw [sum_nodes]
  apply total (rows h)
  intro Y t v i c a
  apply (folded (fileLift h v c) a).count sameSpot
  intro Z u w p d e
  apply every ((rows h).lift (fun z => v (w z)) (c.lift w d))
  intro W r g j l b
  have z := fileLift (fileLift (fileLift h v c) w d) g l
  exact implies (has (folded z b) (e.lift g l))
    (Flag.lt b ((a.lift w d).lift g l)).neg

theorem starTest {p : X → Point} (h : FileRead s f) (a : Index s i) (r : Spot s p) :
    Count s (fun x => (star (solid (f x)) (i x) (p x)).card) := by
  apply amount (rows h)
  intro Y t v j c b
  have g := fileLift h v c
  exact (jointTest g (indexLift a v c) b).both (has (folded g b) (r.lift v c))

end ContinuousBlooming.Drawings.Integer.Gate
end
