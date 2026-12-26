import GridIndexedOrder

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

structure SourceQ (s : X → Word) (v : X → Source) : Prop where
  word : Computes s (fun x => NCLWord.encode (v x).I)
  policy : ∀ x, Serial.Policy (v x).I
  standard : ∀ x, (v x).r = enumeration _
  
namespace SourceQ

theorem weaken (u : SourceQ s v) {D : X → Type} (c : ∀ x, D x → Word) :
    SourceQ (Computes.extend s c) (fun y => v y.1) :=
  ⟨u.word.weaken c,fun y => u.policy y.1,fun y => u.standard y.1⟩

theorem site (u : SourceQ s v) {i : ∀ x, Site (v x).I}
    (h : Computes s (fun x => code (i x))) : Tally s (fun x => ((v x).r (i x)).val) := by
  have l := Address.site_list u.word u.policy
  apply (l.rank (i:=i) h).change
  intro x
  dsimp only
  rw [u.standard x]
  rfl

theorem id (u : SourceQ s v) {i : ∀ x, Identifier (v x).I}
    (h : Computes s (fun x => code (i x))) : IDQ s v i :=
  (u.site (i:=fun x => (false,i x)) ((Computes.const s [false]).pair h)).pair
    (u.site (i:=fun x => (true,i x)) ((Computes.const s [true]).pair h))

theorem size (u : SourceQ s v) (b : Bool) :
    Tally s (fun x => count (v x).I b) := by
  cases b
  · exact (Serial.board u.word).1.card
  exact (Serial.board u.word).2.1.card

open Clear.Order.Layout (rep bound limits)
open SaddleKin (Side)

theorem rep_time {m i : X → ℕ} (d : Side) (a : Tally s m) (w : Tally s i) :
    Tally s (fun x => (Fill.index (2*m x+3) (rep d (m x) (i x))).val) := by
  apply (Address.rep_cost d a w).change
  intro x
  have h := (bound d (m x) (i x)).trans (limits d (m x)).2
  dsimp only
  rw [Fill.index_value (by omega)]

theorem rep_id (u : SourceQ s v) (b : Bool) {k : X → ℕ} (h : Tally s k) :
    Computes s (fun x => code (rail (v x).I b false (k x)).2) := by
  cases b
  · exact Address.left_id (I:=fun x => (v x).I)
      (j:=fun x => Fill.index (2*count (v x).I false+3) (rep .left (count (v x).I false) (k x)))
      (rep_time .left (u.size false) h)
  exact Address.right_id u.word
    (j:=fun x => Fill.index (2*count (v x).I true+3) (rep .right (count (v x).I true) (k x)))
    (rep_time .right (u.size true) h)

theorem rail_time (u : SourceQ s v) (b c : Bool) {k : X → ℕ} (h : Tally s k) :
    Tally s (fun x => ((v x).r (rail (v x).I b c (k x))).val) := by
  have z := u.site (i:=fun x => (c,(rail (v x).I b false (k x)).2))
    ((Computes.const s [c]).pair (u.rep_id b h))
  cases b <;> exact z

theorem axis (u : SourceQ s v) (b : Bool) :
    IDQ s v (fun x => if b then highID (v x).I else lowID (v x).I) := by
  apply u.id
  apply (u.rep_id b (u.size b)).change
  intro x
  exact congrArg (fun a : Site (v x).I => Serial.code a.2) (rail_ends (v x).I b false).1

theorem apex (u : SourceQ s v) (b : Bool) :
    IDQ s v (fun x => if b then eastID (v x).I else westID (v x).I) := by
  apply u.id
  apply (u.rep_id b (Tally.const s 0)).change
  intro x
  exact congrArg (fun a : Site (v x).I => Serial.code a.2) (rail_ends (v x).I b false).2

theorem hub_time (u : SourceQ s v) : Computes s (fun x => hubCode (v x).labels) := by
  have z (c : Bool) := (((u.axis false).address c).pair ((u.axis true).address c)).pair
    (((u.apex false).address c).pair ((u.apex true).address c))
  exact (z false).pair (z true)

theorem rail_list (u : SourceQ s v) (b c : Bool) :
    Computes s (fun x => railCode (count (v x).I b) ((v x).reps b) c) := by
  let n := fun x => count (v x).I b + 1
  let idx := Computes.num (n:=n)
  have h : Tally (Computes.extend s idx) (fun y => y.2.val) := Computes.inner s idx
  have p := (u.weaken idx).rail_time b c h
  have t : Tally s n := (u.size b).add (Tally.const s 1)
  let f := fun x (i : Fin (n x)) => (v x).reps b c i.val
  apply (each (f:=idx) (l:=fun x => List.finRange (n x))
    (j:=fun x => PathList.tag (m:=Fintype.card (Site (v x).I))) f t.range p).change
  intro x
  exact congrArg (FiniteDrawing.Binary.pack PathList.tag) (map_of (f x))

theorem rail_code (u : SourceQ s v) (b : Bool) : Computes s (fun x => (v x).codeRail b) :=
  (u.size b).pair ((u.rail_list b false).pair (u.rail_list b true))

theorem raw_table (u : SourceQ s v)
    (a : VecQ (Computes.extend s (Serial.labels (fun x => Site (v x).I)))
      (fun y => (v y.1).input y.2)) :
    Table s (n:=fun x => (v x).size) (fun x => (v x).raw) := by
  have z := sorted_table (u:=fun x => (v x).input) (Address.site_list u.word u.policy) a
  apply z.change
  intro x
  exact congrArg (fun r : Site (v x).I ≃ Fin (v x).size =>
    FiniteDrawing.Binary.pack vcode (List.ofFn ((v x).input ∘ r.symm))) (u.standard x).symm

theorem source (u : SourceQ s v)
    (a : VecQ (Computes.extend s (Serial.labels (fun x => Site (v x).I)))
      (fun y => (v y.1).input y.2))
    (e : Tally s (fun x => (v x).e)) (l : VecQ s (fun x => (v x).west))
    (r : VecQ s (fun x => (v x).east)) :
    Computes s (fun x => (v x).code) :=
  (u.raw_table a).pair (u.hub_time.pair (e.pair ((l.pair r).pair
    ((u.rail_code false).pair (u.rail_code true)))))

#print axioms source
end SourceQ
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
