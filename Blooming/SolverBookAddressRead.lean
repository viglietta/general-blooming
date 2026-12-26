import SolverBookAddress

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg3 (encodeList_append)
open SectionF.RegisteredIteration
open FiniteDrawing.Compile.Serial (Computes)
open Growth (Rooted)
open Balanced (pack pad)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι : Type} {T : Rooted ι} {i j : ι} {s : Word} {c : ι → Word}

variable {X : Type} {src : X → Word} {F : X → Type}
    {code : ∀ x, F x → Word} {tree : ∀ x, Rooted (F x)}
    {faces : ∀ x, List (F x)} {start : ∀ x, F x}

structure Parents (src : X → Word) (code : ∀ x, F x → Word)
    (tree : ∀ x, Rooted (F x)) : Prop where
  above : Computes (Computes.extend src code)
    (fun y => code y.1 ((tree y.1).parent y.2))
  root : Computes (Computes.extend src code)
    (fun y => [decide (y.2 = (tree y.1).root)])

theorem action (p : Parents src code tree) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ x, Acts (tree x) (src x) (code x) u := by
  let c := fun y : Sigma F => pack (code y.1)
  let d := Computes.extend src code
  let w := Computes.extend d c
  have b := ((Computes.outer src code).weaken c).pair (p.above.weaken c)
  have r := Computes.inner d c
  have a := (Computes.inner src code).weaken c
  have t := r.cat (a.pair (Computes.const w []))
  obtain ⟨u,f,e⟩ := (p.root.weaken c).choose (Computes.source w) (b.pair t)
  refine ⟨u,f,fun x => ⟨?_,?_⟩⟩
  · intro l
    simpa [w,d,c,Computes.extend,cell] using
      e ⟨⟨x,(tree x).root⟩,l⟩
  intro i j l
  have k : pack (code x) (l++[i]) =
      pack (code x) l ++ pairWords (code x i) [] := by
    rw [pack,List.map_append,encodeList_append]
    rfl
  rw [cell,cell,k]
  simpa [w,d,c,Computes.extend,j] using e ⟨⟨x,i⟩,l⟩

private theorem width_cost (v : Count src (fun x => (pack (code x) (faces x)).length)) :
    Count src (fun x => width (src x).length (pack (code x) (faces x)).length) := by
  let a := Count.const src 2
  let b := Count.const src 1
  have h := (a.mul (Balanced.length (Computes.source src))).add b
  have z := (a.mul (h.add v)).add b
  exact (a.mul (z.add (v.mul ((a.mul v).add b)))).add b

theorem read (p : Parents src code tree)
    (full : ∀ x, Function.Bijective (faces x).get)
    (order : Computes src (fun x => pack (code x) (faces x)))
    (here : Computes src (fun x => code x (start x))) :
    Computes src (fun x => pack (code x) (climb (tree x) (start x))) := by
  have n := Balanced.length order
  have cost := width_cost n
  have beginAt : Computes src (fun x => cell (src x) (code x) (start x) []) :=
    ((Computes.source src).pair here).pair (Computes.const _ [])
  obtain ⟨u,f,e⟩ := action p
  have done := Balanced.loop_time f (Balanced.pad_time beginAt cost) n
  apply ((done.map firstWord_polyTime).map secondWord_polyTime).change
  intro x
  have h (j : F x) : (code x j).length ≤ (pack (code x) (faces x)).length := by
    obtain ⟨i,rfl⟩ := (full x).2 j
    exact code_bound _ (List.get_mem _ _)
  have l := (length (tree x) (start x) (faces x) (full x)).trans
    (Balanced.size (code x) (faces x))
  rw [run (e x) h _ _ _ (by simp) l]
  simp only [pad,firstWord_pair,cell,secondWord_pair,List.nil_append]

theorem all (p : Parents src code tree)
    (full : ∀ x, Function.Bijective (faces x).get)
    (order : Computes src (fun x => pack (code x) (faces x))) :
    Computes (Computes.extend src code)
      (fun y => pack (code y.1) (climb (tree y.1) y.2)) := by
  let c := fun y : Sigma F => code y.1
  let t := fun y : Sigma F => tree y.1
  have q : Parents (Computes.extend src code) c t := by
    have a := ((Computes.outer src code).weaken c).pair
      (Computes.inner (Computes.extend src code) c)
    let j := fun y : Sigma (fun y : Sigma F => F y.1) => (⟨y.1.1,y.2⟩ : Sigma F)
    exact ⟨p.above.lift j a,p.root.lift j a⟩
  exact read (X:=Sigma F) (F:=fun y => F y.1) (faces:=fun y => faces y.1) (start:=fun y => y.2) q
    (fun y => full y.1) (order.weaken code) (Computes.inner src code)

#print axioms action
#print axioms all
end TriangleTree.Book.Development.Address
