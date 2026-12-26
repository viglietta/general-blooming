import GridIndexedWall

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Short.Writer
open Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing.Zig (Panel)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Complexity ConvexUnfolding PairedInteger PairedInteger.PathList
open scoped Classical
set_option maxHeartbeats 210000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (code Listed)
open Blade.Joint (Corner)
open Bridge.GateInit
open Development
open Bridge
variable {X : Type} {s : X → Word}
variable {v : X → Source}

theorem row_map {D E : Type} (k : D → E) (f g : Bool → D) (b : Bool) (j : Fin 2) :
    k ∘ Casing.rowPair f g b j = Casing.rowPair (k ∘ f) (k ∘ g) b j := by
  funext c
  cases b <;> by_cases d : j = 0 <;> simp only [Casing.rowPair,d,ite_false,ite_true,Bool.false_eq_true]
  all_goals cases c <;> rfl

theorem row_sewn {k : ℕ} (I : SingleCut.Instance k) (p : Wall I) (j : Fin 2) :
    let m := mounted I p
    let f := side (endID I p) m (flip I p)
    sewn I (wall I p j) = Casing.rowPair (f m) (f (!m)) m j := by
  intro m f
  cases p with
  | none =>
    change (sew I ∘ reverseCut I) ∘
      Casing.rowPair (Rim.name false ∘ bridgeIDs I) (Rim.name true ∘ bridgeIDs I) false j = _
    rw [row_map]
    rfl
  | some p =>
    change (sew I ∘ reverseCut I) ∘
      Casing.rowPair (Rim.mount (Cover.select I) (u I) p) (Rim.extra p) (Cover.select I p).1 j = _
    rw [row_map]
    rfl

variable {w : ∀ x, Wall (v x).I} {j : X → Fin 2}
theorem WallQ.corners (z : WallQ s v w) (a : Tally s (fun x => (j x).val)) (c : Corner) :
    Computes s (fun x => code (sewn (v x).I (wall (v x).I (w x) (j x)) c)) := by
  let u := fun x => Repaired.mounted (v x).I (w x)
  let f := fun x => side (endID (v x).I (w x)) (u x) (Repaired.flip (v x).I (w x))
  have g {t : X → Bool} (d : FlagQ s t) (b : Bool) :
      Computes s (fun x => code (f x (t x) b)) :=
    d.pair (z.endpoint (z.mounted.swap (z.flip.swap (b:=fun _ => b) (Computes.const _ [b]))))
  apply (Address.pair_read (E:=fun x => Site (v x).I) (u:=fun x => f x (u x))
    (v:=fun x => f x (!(u x))) (b:=u) (k:=j) z.mounted a (g z.mounted) (g z.mounted.flip) c).change
  intro x
  exact congrArg (fun r => Serial.code (r c)) (row_sewn (v x).I (w x) (j x)).symm

theorem SourceQ.query (u : SourceQ s v) {q : ∀ x, (v x).Query}
    (t : Tagged s v (fun x => (q x).t)) (a : FlagQ s (fun x => (q x).strip))
    (b : FlagQ s (fun x => (q x).side)) (c : FlagQ s (fun x => (q x).first)) :
    Computes s (fun x => (v x).queryCode (q x)) :=
  (u.header t).pair ((u.record t 17).pair ((u.record (u.next t) 17).pair (a.pair (b.pair c))))

def Source.faceCode (v : Source) (c : Corner) (t : Skin v.I) :=
  pairWords (v.directionCode t) (ones (v.r (sewn v.I t c)).val)

theorem WallQ.read (z : WallQ s v w) (u : SourceQ s v) (a : Tally s (fun x => (j x).val))
    (c : Corner) : Computes s (fun x => (v x).faceCode c (wall (v x).I (w x) (j x))) := by
  let q : ∀ x, (v x).Query := fun x => ⟨owner (v x).I (w x),true,
    Short.flag (v x).I (w x) (j x),leftFlag (v x).I (w x)⟩
  have b := u.query (q:=q) z.tag (Computes.const _ [true]) (z.flag u (j:=j) a) (z.left u)
  have d := u.site (i:=fun x => sewn (v x).I (wall (v x).I (w x) (j x)) c) (z.corners (j:=j) a c)
  apply (b.pair d).change
  intro x
  have e : q x = (v x).query (wall (v x).I (w x) (j x)) := by
    unfold q; cases w x <;> rfl
  exact congrArg (fun r => pairWords ((v x).queryCode r)
    (ones ((v x).r (sewn (v x).I (wall (v x).I (w x) (j x)) c)).val)) e

theorem SourceQ.cover (u : SourceQ s v) {i : ∀ x, Tag (v x).I}
    (h : Computes s (fun x => code (i x))) (c : Corner) (b : Bool) :
    Computes s (fun x => (v x).faceCode c (if b then Rim.bottom (i x) else Rim.top (i x))) := by
  have t := tagged_piece (v:=v) (i:=i) h
  have p := (u.at_corner t c).address b
  let q : ∀ x, (v x).Query := fun x => ⟨piece (v x).I (i x),false,b,false⟩
  have d := u.query (q:=q) t (Computes.const _ [false]) (Computes.const _ [b]) (Computes.const _ [false])
  cases b <;> exact d.pair p

theorem SourceQ.read (u : SourceQ s v) (c : Corner) :
    Address.Read (A:=fun x => Skin (v x).I) s (fun x => (v x).faceCode c) := by
  let T := fun x => Tag (v x).I
  let D := fun x => Σ _ : Outer (v x).I, Fin 2
  let k := Serial.labels T
  let l := Serial.labels D
  let Z := fun _ : X => Fin 2
  let m := Serial.labels Z
  refine Address.either (A:=fun x => Rim.Core (T x)) (B:=D) (s:=s) _ ?_ ?_
  · refine Address.either (A:=fun x => T x ⊕ Z x) (B:=T) (s:=s) _ ?_ ?_
    · refine Address.either (A:=T) (B:=Z) (s:=s) _ ?_ ?_
      · exact (u.weaken k).cover (i:=fun y => y.2) (Computes.inner s k) c false
      change Computes (Computes.extend s m) (fun y => (v y.1).faceCode c (wall (v y.1).I none y.2))
      exact WallQ.read (s:=Computes.extend s m) (v:=fun y => v y.1) (w:=fun _ => none)
        (j:=fun y => y.2) (u.weaken m).bridge (u.weaken m) (Computes.inner s m) c
    exact (u.weaken k).cover (i:=fun y => y.2) (Computes.inner s k) c true
  have a : Computes (Computes.extend s l) (fun y => pairWords (code y.2.1) (code y.2.2)) :=
    Computes.inner s l
  change Computes (Computes.extend s l) (fun y => (v y.1).faceCode c (wall (v y.1).I (some y.2.1) y.2.2))
  exact WallQ.read (s:=Computes.extend s l) (v:=fun y => v y.1) (w:=fun y => some y.2.1)
    (j:=fun y => y.2.2) ((u.weaken l).strip (p:=fun y => y.2.1) a.fst) (u.weaken l) a.snd c

#print axioms SourceQ.read
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
