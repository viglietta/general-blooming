import GateGeoTriple
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word}

open Set
open Bridge.Emit (head_poly tail_poly)
open Binary (pack encodeSample encodeVec)
open Triangles (solid)
variable {f : X → File}

abbrev RowFile (s : X → Word) (f : X → File) := Computes s (fun x => code (f x))
abbrev Size (f : File) := (embed f).length

theorem RowFile.size (h : RowFile s f) : Tally s (fun x => Size (f x)) :=
  packedLength (xs:=fun x => embed (f x)) (code:=pack encodeSample) h

theorem literal {z : X → ℤ} (h : Computes s (fun x => (ExplicitFile.literal (z x)).code)) :
    RealQ s (fun x => (ExplicitFile.literal (z x)).eval) := by
  have u := h.map (tail_poly polyTime_id)
  have v := (u.map (head_poly polyTime_id)).pair (u.map (tail_poly polyTime_id))
  refine ⟨fun x => (z x:ℚ),v.change ?_,?_⟩
  · intro x
    simp [qcode,ExplicitFile.literal,FreeNet.Physical.Formula.code]
    rfl
  intro x
  simp [ExplicitFile.literal_eval]

theorem vector {p : X → Triple} (h : Computes s (fun x => encodeVec (vectorOf (p x)))) :
    Coord s (fun x => Binary.point (vectorOf (p x))) :=
  ⟨literal (z:=fun x => (p x).1) h.fst,literal (z:=fun x => (p x).2.1) h.snd.fst,
    literal (z:=fun x => (p x).2.2) h.snd.snd⟩

def PairQ (s : X → Word) (p : X → Point × Point) :=
  Coord s (fun x => (p x).1) ∧ Coord s (fun x => (p x).2)

theorem PairQ.lift {p : X → Point × Point} (a : PairQ s p)
    {g : Y → X} (h : Computes t (fun y => s (g y))) : PairQ t (fun y => p (g y)) :=
  ⟨a.1.lift h,a.2.lift h⟩

theorem sample {v : X → Binary.Sample} (h : Computes s (fun x => encodeSample (v x)))
    (p : ∀ x, ∃ u, v x = entry u) : PairQ s (fun x => Binary.coords (v x)) := by
  choose q g using p
  rw [funext g] at h ⊢
  exact ⟨vector (p:=fun x => (q x).1) h.fst,vector (p:=fun x => (q x).2) h.snd⟩

theorem literal_entry (f : File) (i : Fin (Size f))
    (a : Fin ((embed f).get i).length) : ∃ u, ((embed f).get i).get a = entry u := by
  have q := List.get_mem _ a
  have l := List.get_mem (embed f) i
  obtain ⟨r,_,e⟩ := List.mem_map.mp l
  exact (List.mem_map.mp (e.symm ▸ q : ((embed f).get i).get a ∈ r.map entry)).imp
    fun _ t => t.2.symm

abbrev Pairs (s : X → Word) (A : X → Finset (Point × Point)) :=
  Scan PairQ s (fun x => (A x : Set (Point × Point)))

theorem RowFile.row (h : RowFile s f) {i : ∀ x, Fin (Size (f x))}
    (u : Tally s (fun x => (i x).val)) :
    Pairs s (fun x => solid (f x) (i x)) := by
  let a := fun x => (embed (f x)).get (i x)
  have j : Computes s (fun x => pack encodeSample (a x)) :=
    packedEntry (xs:=fun x => embed (f x)) (i:=i) h u
  have l := packedLength j
  let w := fun x (b : Fin (a x).length) => Binary.coords ((a x).get b)
  have e (x : X) : (↑(solid (f x) (i x)) : Set (Point × Point)) = Set.range (w x) := by
    ext z
    change z ∈ ((a x).map Binary.coords).toFinset ↔ _
    rw [List.mem_toFinset,List.mem_map]
    simp only [List.mem_iff_get,Set.mem_range,w]
    exact ⟨fun ⟨_,⟨k,rfl⟩,p⟩ => ⟨k,p⟩,fun ⟨k,p⟩ => ⟨_,⟨k,rfl⟩,p⟩⟩
  apply Scan.change (A:=fun x => Set.range (w x)) _ (fun x => (e x).symm)
  refine ⟨fun _ => finite_range _,?_⟩
  intro Y t g z P k
  let n := fun y => (a (g y)).length
  let t' := Computes.extend t (Computes.num (n:=n))
  have m : Computes t' (fun y => t y.1) := Computes.outer _ _
  have b : Tally t' (fun y => y.2.val) := Computes.inner _ _
  have r : Computes t' (fun y => encodeSample ((a (g y.1)).get y.2)) :=
    packedEntry (s:=t') (xs:=fun y => a (g y.1)) (i:=fun y => y.2) ((j.lift g z).lift Sigma.fst m) b
  have c : PairQ t' (fun y => w (g y.1) y.2) :=
    sample r (fun y => literal_entry _ _ _)
  have d := Can.indices (l.lift g z) (fun y v => P y (w (g y) v))
    (k Sigma.fst m _ c (fun y => ⟨y.2,rfl⟩))
  exact d.change (fun _ => by simp)

variable {S : X → Finset (Point × Point)}

theorem Pairs.side (a : Pairs s S) (b : Bool) :
    Cloud s (fun x => (if b then Prod.snd else Prod.fst) '' (↑(S x) : Set (Point × Point))) := by
  cases b
  · exact a.image (K:=Coord) (fun _ => Prod.fst) (fun _ _ _ v => v.1)
  exact a.image (K:=Coord) (fun _ => Prod.snd) (fun _ _ _ v => v.2)

theorem Pairs.rigid (a : Pairs s S) :
    Can s (fun x => ∀ p ∈ S x, ∀ q ∈ S x, sqDist p.1 q.1 = sqDist p.2 q.2) := by
  apply a.all (fun x p => ∀ q ∈ S x, sqDist p.1 q.1 = sqDist p.2 q.2)
  intro Y t g c p v _
  apply (a.lift c).all (fun y q => sqDist (p y).1 q.1 = sqDist (p y).2 q.2)
  intro Z r k l q w _
  have b := v.lift l
  exact (b.1.distance w.1).eq (b.2.distance w.2)

#print axioms RowFile.row
#print axioms Pairs.rigid
end ContinuousBlooming.Drawings.Integer.Gate
end
