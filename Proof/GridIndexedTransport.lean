import GridIndexedComplete

namespace SaddleMount.TrianglePair.Wing
open ExplicitNormal Approx Approx.Quant Zig
variable {α β : Type}

def Hub.rename (h : Hub α) (r : α → β) : Hub β :=
  ⟨r h.a,r h.b,r h.x,r h.w,r h.c,r h.d,r h.y,r h.z⟩

def Window.rename (w : Window α) (r : α → β) : Window β :=
  ⟨r w.a,r w.b,r w.x,r w.c,r w.d,r w.f,r w.y,r w.l⟩

def Zig.Panel.rename (r : α → β) (t : Panel α) : Panel β :=
  ⟨t.window.rename r,t.before,t.off,t.along⟩

variable (r : α → β) (g : β → V) (K : ℕ) (s : Boundary)

theorem Hub.rename_port (h : Hub α) (n m : V) (a b : Bool) :
    (h.rename r).port g K n m a b = h.port (g ∘ r) K n m a b := by
  cases a <;> cases b <;> rfl

theorem Zig.rename_rest (l : List (Window α)) :
    rest g K s (l.map (fun w => w.rename r)) =
    (rest (g ∘ r) K s l).map (Panel.rename r) := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => rw [List.map_cons,rest,rest,List.map_cons,ih]; rfl

theorem Zig.rename_batch (l : List (Window α)) :
    batch g K s (l.map (fun w => w.rename r)) =
    (batch (g ∘ r) K s l).map (Panel.rename r) := by
  cases l with
  | nil => rfl
  | cons w l => rw [List.map_cons,batch,batch,List.map_cons,rename_rest]; rfl

theorem Zig.rename_line (v : Bool → ℕ → α) (n : ℕ) :
    line (fun b => r ∘ v b) n = (line v n).map (fun w => w.rename r) := by
  rw [line,line,List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Window.rename,Zig.window,apply_ite r]

theorem Zig.rename_points (ts : List (Panel α)) :
    (ts.map (Panel.rename r)).flatMap Panel.points =
    (ts.flatMap Panel.points).map (Prod.map r id) := by
  induction ts with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons,List.flatMap_cons,ih,List.flatMap_cons,List.map_append]
    rfl

theorem Zig.rename_assign (r : α ≃ β) (P : α → V) (l : List (α × V)) :
    assign (P ∘ r.symm) (l.map (Prod.map r id)) = assign P l ∘ r.symm := by
  funext x
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,y⟩ := a
    simp only [List.map_cons,Prod.map_apply,id_eq,Function.comp_apply,assign] at *
    rw [ih,Equiv.symm_apply_eq]

end SaddleMount.TrianglePair.Wing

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

def initialEntries (g : Points I) (K : ℕ) (n m : V) : List (Site I × V) :=
  let h := hub I
  let s := h.port g K n m false false
  let t := h.port g K n m true true
  [(h.c,s.c),(h.d,t.c),(h.y,s.d),(h.z,t.d)]

theorem initial_ok (g : Points I) (K : ℕ) (n m : V) :
    assign g (initialEntries I g K n m) = eight I g K n := by
  funext i
  obtain ⟨b,i⟩ := i
  cases b
  · rw [eight_front]
    simp [initialEntries,hub,assign]
  simp only [initialEntries,assign,hub,Prod.mk.injEq,true_and,eight,pack,ite_true]
  rfl

theorem grid_transport (r : Site I ≃ Fin (Fintype.card (Site I))) (g : Points I)
    (e B : ℕ) :
    ((hub I).rename r).grid (g ∘ r.symm) Fin.val e B (Fintype.card (Site I)) =
    ((hub I).grid g (fun i => (r i).val) e B (Fintype.card (Site I))) ∘ r.symm := by
  funext i
  simp only [Hub.grid,Grid.Anchored.cloud,Hub.rename,Hub.boost,Hub.scale,
    Grid.Anchored.index,Function.comp_apply,Equiv.symm_apply_apply,Equiv.symm_apply_eq,
    Equiv.apply_symm_apply]
  rfl

#print axioms grid_transport
end Short
end TriangleTree.Book.Jacket.Repaired
end
