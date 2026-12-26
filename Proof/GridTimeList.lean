import GridTimePoint

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones size_poly size_spec)
open SectionF.RegisteredListFold (nthWord_polyTime encodeList)

variable {X A : Type} {s : X → Word} {xs : X → List A} {code : A → Word} {b n : X → ℕ}

theorem packedLength (h : Computes s (fun x => pack code (xs x))) :
    Tally s (fun x => (xs x).length) := by
  apply (h.map size_poly).change
  intro x
  rw [pack,size_spec,List.length_map]

theorem packedEntry (h : Computes s (fun x => pack code (xs x))) {i : ∀ x, Fin (xs x).length}
    (p : Tally s (fun x => (i x).val)) :
    Computes s (fun x => code ((xs x).get (i x))) := by
  apply ((h.pair p).map nthWord_polyTime).change
  intro x
  exact FiniteDrawing.Compile.Indexed.lookup code (xs x) (i x)

theorem pack_rows {A B : Type} (l : List A) (f : A → B) (g : B → Word) :
    l.flatMap (fun i => pairWords (g (f i)) []) = pack g (l.map f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,ih]
    simp [pack,encodeList,pairWords]

theorem packedRange (h : Tally s n) (u : ∀ x, Fin (n x) → A)
    (step : Computes (Computes.extend s (Computes.num (n:=n)))
      (fun y => code (u y.1 y.2))) :
    Computes s (fun x => pack code ((List.finRange (n x)).map (u x))) := by
  apply (Computes.many (fun x i => pairWords (code (u x i)) []) h.range
    (step.pair (Computes.const _ []))).change
  intro x
  exact pack_rows (List.finRange (n x)) (u x) code

def gridInput (b : ℕ) (vs : List V) := pairWords (ones b) (pack vcode vs)
def gridEntry (b : ℕ) (vs : List V) (i : Fin vs.length) :=
  tagPoint b vs.length.log2.succ i.val (vs.get i)
def gridList (b : ℕ) (vs : List V) := (List.finRange vs.length).map (gridEntry b vs)

theorem grid_time {vs : X → List V}
    (h : Computes s (fun x => pack vcode (vs x))) (p : Tally s b) :
    Computes s (fun x => pack vcode (gridList (b x) (vs x))) := by
  let size := fun x => (vs x).length
  let idx := Computes.num (n:=size)
  have sizeQ : Tally s size := packedLength h
  apply packedRange sizeQ (fun x => gridEntry (b x) (vs x))
  have i : Tally (Computes.extend s idx) (fun y => y.2.val) := Computes.inner s idx
  have e : VecQ (Computes.extend s idx) (fun y => (vs y.1).get y.2) :=
    packedEntry (s:=Computes.extend s idx) (xs:=fun y => vs y.1) (i:=fun y => y.2) (h.weaken idx) i
  exact e.tagPoint (p.weaken idx) (sizeQ.bits.weaken idx) i

theorem grid_program : ∃ u : Word → Word, PolyTime u ∧ ∀ b vs,
    u (gridInput b vs) = pack vcode (gridList b vs) := by
  let input := fun y : ℕ × List V => gridInput y.1 y.2
  have h : Computes input (fun y => pack vcode y.2) := (Computes.source input).snd
  have p : Tally input Prod.fst := (Computes.source input).fst
  obtain ⟨u,t,r⟩ := grid_time (vs:=Prod.snd) h p
  exact ⟨u,t,fun b vs => r (b,vs)⟩

theorem grid_certificate {B : ℕ} (b : ℕ) (vs : List V)
    (h : ∀ v ∈ vs, ‖lift v‖ ≤ 2^B) :
    Grid.Robust b B (Grid.costs b vs.length) (fun i => lift (vs.get i)) (gridEntry b vs) := by
  have e : gridEntry b vs =
      (fun i : Fin vs.length => Grid.point b vs.length.log2.succ (lift (vs.get i)) i.val) :=
    funext (fun i => tagPoint_eq _ _ _ _)
  rw [e]
  exact Grid.robust_grid b (fun i => h _ (List.get_mem vs i)) Fin.val_injective
    (fun i => Grid.rank_size i.isLt)

theorem grid_verified : ∃ u : Word → Word, PolyTime u ∧ ∀ b (vs : List V),
    ∃ q : Fin vs.length → V,
      u (gridInput b vs) = pack vcode ((List.finRange vs.length).map q) ∧
      ∀ B : ℕ, (∀ v ∈ vs, ‖lift v‖ ≤ 2^B) →
        Grid.Robust b B (Grid.costs b vs.length) (fun i => lift (vs.get i)) q := by
  obtain ⟨u,t,f⟩ := grid_program
  exact ⟨u,t,fun b vs => ⟨gridEntry b vs,f b vs,fun _ h => grid_certificate _ _ h⟩⟩

#print axioms grid_program
#print axioms grid_verified

end PairedInteger
