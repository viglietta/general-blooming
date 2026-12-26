import GridIndexedSkeleton

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 640000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing (Hub)
open TriangleTree.Deform
open SaddleMount.TrianglePair.Wing.Zig (Panel)
open TriangleTree.Balance.Zigzag (Cut tip stop)
variable {g : Points I} {f : Site I → R} {K e h B p : ℕ} {n m : V}

def wingTile : (b : Bool) → Cut (count I b) → Piece I
  | false,j => .inr (.inl (.wing j))
  | true,j => .inr (.inr (.wing j))

def wingSkin (b : Bool) (j : Cut (count I b)) (c : Bool) : Skin I :=
  let i := tag I (wingTile I b j)
  if c then Rim.bottom i else Rim.top i

theorem wing_corners (b : Bool) (j : Cut (count I b)) (c : Bool) :
    (c, firstID I (wingTile I b j)) = rail I b c (TriangleTree.Balance.Zigzag.start j) ∧
    (c, secondID I (wingTile I b j)) = rail I b c (stop j) ∧
    (c, pick I (wingTile I b j)) = rail I b c (tip j) := by
  have neq : slot I (wingTile I b j) ≠ .hi := by cases b <;> intro h <;> cases h
  rw [secondID,ite_eq_right neq]
  cases b <;> exact ⟨rfl,rfl,rfl⟩

def wingFace (t : Panel (Site I)) (b : Bool) := if b then t.bottom else t.top

def support (t : Quant.Triangle (Site I)) : Set (Site I) := {t.a.1,t.b.1,t.c.1}

theorem wing_support (b : Bool) (j : Cut (count I b)) (c : Bool) {t : Panel (Site I)}
    (a : t.window = Wing.Zig.window (rail I b) j) :
    support I (wingFace I t c) = range (sewn I (wingSkin I b j c)) := by
  obtain ⟨x,y,z⟩ := wing_corners I b j c
  rw [wingSkin,cover_face,(card I _).2.2.2,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_singleton,x,y,z]
  cases c <;> simp only [wingFace,Bool.false_eq_true,ite_false,ite_true,support,
    Panel.top,Panel.bottom,a,Wing.Zig.window,Wing.Zig.kept,Wing.Zig.lost]
  all_goals split
  all_goals first | rfl | (ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto)

theorem panel_member (g : Points I) (K : ℕ) (n m : V) (b : Bool) (j : Cut (count I b)) :
    ∃ t ∈ panels I g K n m b, t.window = Wing.Zig.window (rail I b) j := by
  apply List.mem_map.mp
  rw [panels,Wing.Zig.windows]
  exact List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩

theorem indexed_wings (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) (b : Bool) (j : Cut (count I b)) (c : Bool) :
    ∃ t ∈ (panels I g K n m b).flatMap Panel.faces,
      t.Valid (skeleton I g K n m) ∧ support I t = range (sewn I (wingSkin I b j c)) := by
  obtain ⟨t,i,w⟩ := panel_member I g K n m b j
  have d := (panels_ok I q s lim b t i).2
  exact ⟨wingFace I t c,List.mem_flatMap.mpr ⟨t,i,by cases c <;> simp [Panel.faces,wingFace]⟩,
    by cases c; exact d.front; exact d.rear,wing_support I b j c w⟩

theorem shell_wings (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) (b : Bool) (j : Cut (count I b)) (c : Bool) :
    OnPlane (skeleton I g K n m) (range (sewn I (wingSkin I b j c))) := by
  obtain ⟨t,_,v,tg⟩ := indexed_wings I q s lim b j c
  rw [← tg,support]
  apply triangle_plane (n:=t.n)
  obtain ⟨x,y,z,ok⟩ := v
  rw [← x,← y,← z]
  exact ok

#print axioms indexed_wings
#print axioms shell_wings
end TriangleTree.Book.Jacket.Repaired
end
