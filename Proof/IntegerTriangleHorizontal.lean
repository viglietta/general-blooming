import IntegerTriangleAnswer

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal (V)
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open Growth.Cover Casing
open SaddleMount.TrianglePair.Approx
open ContinuousBlooming.Drawings
open TriangleTree.SmallTest
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

theorem horizontal_file {α : Type} (ls : List α) (x y : α → Corner → V)
    (z : ∀ i c, (y i c).2.2 = 0) :
    ∀ l ∈ Integer.ofMesh (file ls x y), ∀ p ∈ l, p.2.2.2 = 0 := by
  intro l hl p hp
  rw [Integer.ofMesh,List.mem_map] at hl
  obtain ⟨a,ha,rfl⟩ := hl
  rw [file,List.mem_map] at ha
  obtain ⟨i,_,rfl⟩ := ha
  rw [List.mem_map] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl <;> simp [Integer.clear,z,ExplicitFile.scaled]

variable {k : ℕ} {I : SingleCut.Instance k} {Q : Points I} {n : Skin I → V}

theorem horizontal_payload (r : Realized I Q)
    (m : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I Q Y W)
    (h : ∀ i, (indexed I Q i (n i)).Valid Q) :
    ∀ l ∈ payload I Q n, ∀ p ∈ l, p.2.2.2 = 0 := by
  obtain ⟨b,_,_,_⟩ := r
  obtain ⟨_,_,_,_,w⟩ := m
  obtain ⟨v,z⟩ := root_axis I w h
  let U := turntable I v
  let f := triangles I (locatedAt I Q)
  let x := emit I (material I Q) n
  let j := (repairedNet I).root
  have a (c : Corner) : lift (x j c) = (placement I v).f (c.get (f j)) :=
    start I (n:=n) v Q j c
  have hv (c : Corner) : (U.f (c.get (f j))).2.2 = 0 := by
    rw [show U.f (c.get (f j)) = lift (x j c) from (a c).symm]
    have w : (x j c).2.2 = 0 := z c
    simp [lift,w]
  apply horizontal_file
  intro i c
  have e := development (material I Q) n b (placement I v) (read_faces I h) a i c
  have t := (congrArg (fun y => y.2.2) e).trans (terminal_plane b U hv i c)
  simpa only [lift,Rat.cast_eq_zero] using t

#print axioms horizontal_payload
end TriangleTree.Book.Jacket.Repaired.Transfer

namespace ContinuousBlooming.Drawings.Integer.Triangles
open TriangleTree TriangleTree.SmallTest
open FiniteDrawing SaddleShell Complexity Bridge
open FreeNet.Distributed.Twelve.ShellScale.Code
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open TriangleTree.Comparisons

open TriangleTree.Book.Jacket.Repaired
open TriangleTree.Book.Jacket.Repaired.Short.Writer
open FiniteDrawing.Compile.Serial (Computes)

theorem integer_horizontal_reduction :
    (∀ r b, TapeSpace.InPSPACE (language r b)) ∧
    ∀ L, TapeSpace.InPSPACE L → ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : NCLWord.Input) (f : File),
      u w = code f ∧ (check (u w)).headD false = true ∧
      FreeNet.Physical.Drawing.decodeFile (u w) = some (embed f) ∧
      (∀ l ∈ f, l.length = 3 ∧ l.Nodup ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup ∧
        ∀ p ∈ l, p.2.2.2 = 0) ∧
      f.length = 16 * contacts i.2 + 8 * (Fintype.card (A i.2) + Fintype.card (B i.2)) + 20 ∧
      f.length ≤ 2560 * (FreeNet.Source.Wire.wiring i.2).length + 108852 ∧
      Shape f ∧ Drawing.Endpoints (solid f) ∧ Deform.BoundsBall (⋃ d, polygon (solid f) d) ∧
      (∀ d e, d ≠ e → ¬ PlanarFace (polygon (solid f) d ∪ polygon (solid f) e)) ∧
      (L w ↔ i.2.canReverse) ∧
      ∀ r b, (L w ↔ language r b (u w)) ∧
        (L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict) := by
  refine ⟨membership,fun L h => ?_⟩
  obtain ⟨q,n,t,r,m,a⟩ := constructed
  obtain ⟨u,p,e⟩ := Transfer.time (I:=fun i : NCLWord.Input => i.2)
    (Computes.source request) t r
  obtain ⟨i,b,d⟩ := TwoRows.signed_hard L h
  refine ⟨fun w => u (request (i w)),polyTime_comp (g:=u) p b,fun w => ?_⟩
  let f := Transfer.payload (i w).2 (q (i w)) (n (i w))
  have y := output_of_certified (i:=i w) (e (i w)) (Transfer.ready (r (i w)) (m (i w)) (a (i w)))
  have g : Shape f := y.shape
  refine ⟨i w,f,y.written,y.syntax_ok,y.decoded,?_,y.count.trans (exact_count (i w).2),
    y.count.trans_le (linear_bound (i w).2),g,g.endpoints,g.ball,g.different,d w,
    fun r b => ⟨(d w).trans (y.correct r b).1,(d w).trans (y.correct r b).2⟩⟩
  intro l hl
  obtain ⟨v,s,c,z⟩ := g.rows l hl
  exact ⟨v,s,c,z,Transfer.horizontal_payload (r (i w)) (m (i w)) (a (i w)) l hl⟩

#print axioms integer_horizontal_reduction
end ContinuousBlooming.Drawings.Integer.Triangles
end
