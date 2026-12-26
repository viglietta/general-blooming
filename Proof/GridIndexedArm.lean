import GridIndexedStamp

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
namespace Short
open SaddleMount.TrianglePair.Wing.Zig (Panel)
variable {g : Points I} {f : Site I → R} {K e h B p : ℕ} {n m : V}
open TriangleTree.Balance.Zigzag (Cut tip stop)


def wingPanel (g : Points I) (K : ℕ) (n m : V) (b : Bool) (j : Cut (count I b)) :=
  Wing.Zig.read g K ((hub I).port g K n m b b) (paths I b)
    ⟨j.val,by simp only [paths,Wing.Zig.line,List.length_map,List.length_finRange]; exact j.isLt⟩

theorem arm_eq (g : Points I) (K : ℕ) (n m : V) (b : Bool) (j : Cut (count I b)) :
    let t := wingPanel I g K n m b j
    t ∈ panels I g K n m b ∧ t.window = Wing.Zig.window (rail I b) j := by
  let s := (hub I).port g K n m b b
  let a := paths I b
  let i : Fin a.length := ⟨j.val,by simp only [a,paths,Wing.Zig.line,List.length_map,List.length_finRange]; exact j.isLt⟩
  have u : Wing.Zig.read g K s a i ∈ Wing.Zig.batch g K s a := by
    rw [← Wing.Zig.list_eq]
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  have z := Wing.Zig.windows g K s a
  rw [← Wing.Zig.list_eq] at z
  have e := List.getElem_of_eq z.symm i.isLt
  refine ⟨u,?_⟩
  simp only [List.getElem_map,List.getElem_finRange,a,paths,Wing.Zig.line,i] at e
  exact e.symm

def arm (P : Points I) (t : Panel (Site I)) : Stamp I :=
  ⟨P,fun i => if i = t.window.a.2 then t.along.bd else if i = t.window.b.2 then t.off.ac
      else t.along.ac,fun c => if c then t.off.cd else t.off.ab⟩

theorem arm_plates {P : Points I} {b : Bool} {j : Cut (count I b)} {t : Panel (Site I)}
    (u : t.Installed P) (v : t.window = Wing.Zig.window (rail I b) j) (c : Bool) :
    ∀ x ∈ corners I (wingTile I b j), ∀ y ∈ corners I (wingTile I b j),
      Seed (P (c,x)) (P (c,y)) ((arm I P t).plane c) := by
  have f : (wingFace I t c).Valid P := by cases c; exact u.front; exact u.rear
  obtain ⟨a,d,z,w⟩ := f
  rw [a,d,z] at w
  have r := fixed_plane (P:=P) w
  change ∀ x ∈ support I (wingFace I t c), ∀ y ∈ support I (wingFace I t c),
    Seed (P x) (P y) (wingFace I t c).n at r
  rw [wing_support I b j c v,wingSkin,cover_face] at r
  have eq : (arm I P t).plane c = (wingFace I t c).n := by cases c <;> rfl
  intro x hx y hy
  rw [eq]
  exact r _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩

theorem arm_pins {P : Points I} {b : Bool} {j : Cut (count I b)} {t : Panel (Site I)}
    (u : t.Installed P) (v : t.window = Wing.Zig.window (rail I b) j) (w : t.Good g h) :
    ∀ x ∈ corners I (wingTile I b j), Seed (P (false,x)) (P (true,x)) ((arm I P t).pin x) := by
  let r := rail I b
  have e (i : ℕ) (c : Bool) : (c,(r false i).2) = r c i := by cases b <;> rfl
  have tx : (false,t.window.x.2) = t.window.x ∧ (true,t.window.x.2) = t.window.y := by
    rw [v]; exact ⟨e _ _,e _ _⟩
  have ta : (false,t.window.a.2) = t.window.a ∧ (true,t.window.a.2) = t.window.d := by
    rw [v]; exact ⟨e _ _,e _ _⟩
  have tb : (false,t.window.b.2) = t.window.b ∧ (true,t.window.b.2) = t.window.f := by
    rw [v]; exact ⟨e _ _,e _ _⟩
  have sa := w.next.2.2.2.2.right
  have sb := w.branch.2.2.2.2.left
  have sx := w.next.2.2.2.2.left
  rw [u.next.2.1,u.next.2.2.2] at sa
  rw [u.side.1,u.side.2.2.1] at sb
  rw [u.next.1,u.next.2.2.1] at sx
  intro x hx
  by_cases ha : x = t.window.a.2
  · simp only [arm,ite_eq_left ha]
    rw [ha,ta.1,ta.2]
    exact sa
  by_cases hb : x = t.window.b.2
  · simp only [arm,ite_eq_right ha,ite_eq_left hb]
    rw [hb,tb.1,tb.2]
    exact sb
  have mem : (false,x) ∈ support I (wingFace I t false) := by
    rw [wing_support I b j false v,wingSkin,cover_face]
    exact ⟨x,hx,rfl⟩
  change (false,x) ∈ ({t.window.a,t.window.b,t.window.x} : Set (Site I)) at mem
  have ex : x = t.window.x.2 := by
    rcases mem with z|z|z
    · exact (ha (congrArg Prod.snd z)).elim
    · exact (hb (congrArg Prod.snd z)).elim
    exact congrArg Prod.snd z
  simp only [arm,ite_eq_right ha,ite_eq_right hb]
  rw [ex,tx.1,tx.2]
  exact sx

theorem arm_good (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : pathBits I B p h ≤ K) (b : Bool) (j : Cut (count I b)) :
    Good I g h (wingTile I b j) (arm I (skeleton I g K n m) (wingPanel I g K n m b j)) := by
  obtain ⟨a,v⟩ := arm_eq I g K n m b j
  obtain ⟨w,u⟩ := panels_ok I q s lim b _ a
  exact ⟨skeleton_close I q s lim,arm_pins I u v w,arm_plates I u v,
    fun ne => (ne (by cases b <;> rfl)).elim⟩

#print axioms arm_good
end Short
end TriangleTree.Book.Jacket.Repaired
end
