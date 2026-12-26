import GridIndexedPanelTime

namespace SaddleMount.TrianglePair.Wing.Zig
open ExplicitNormal EffectivePlane Approx Approx.Quant Approx.Grid TriangleTree.Deform
open TriangleTree.Balance.Zigzag

variable {α : Type} {n : ℕ} {r : Bool → ℕ → α} {g : α → V} {K : ℕ} {s : Boundary}

theorem rest_windows (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α)) :
    (rest g K s ws).map Panel.window = ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => rw [rest,List.map_cons,ih]; rfl

theorem windows (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α)) :
    (batch g K s ws).map Panel.window = ws := by
  cases ws with
  | nil => rfl
  | cons w ws => rw [batch,List.map_cons,rest_windows]; rfl

theorem labels (g : α → V) (K : ℕ) (s : Boundary) (r : Bool → ℕ → α) (n : ℕ) :
    (((batch g K s (line r n)).flatMap Panel.points).map Prod.fst) =
      (List.finRange (n-1)).flatMap (fun i => [r false (tip (n:=n) i),r true (tip (n:=n) i)]) := by
  have eq (l : List (Panel α)) :
      (l.flatMap Panel.points).map Prod.fst =
        (l.map Panel.window).flatMap (fun w => [w.x,w.y]) := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.flatMap_cons,List.map_append,ih,List.map_cons]; rfl
  rw [eq,windows,line,List.flatMap_map]
  rfl

theorem key {i : α} (u : i ∈ ((batch g K s (line r n)).flatMap Panel.points).map Prod.fst) :
    ∃ b j, 0 < j ∧ j < n ∧ i = r b j := by
  rw [labels] at u
  obtain ⟨j,_,v⟩ := List.mem_flatMap.mp u
  obtain ⟨a,b,c⟩ := order (n:=n) j
  rcases List.mem_cons.mp v with h|h
  · exact ⟨false,tip (n:=n) j,Nat.zero_lt_of_lt a,b.trans_le c,h⟩
  exact ⟨true,tip (n:=n) j,Nat.zero_lt_of_lt a,b.trans_le c,List.mem_singleton.mp h⟩

theorem distinct_tips : Function.Injective (tip (n:=n)) := by
  intro i j h
  have p := i.isLt
  have q := j.isLt
  apply Fin.ext
  unfold tip TriangleTree.Balance.Zigzag.start stop at h
  split_ifs at h <;> omega

theorem fresh (g : α → V) (K : ℕ) (s : Boundary) (u : Unique r n) :
    (((batch g K s (line r n)).flatMap Panel.points).map Prod.fst).Nodup := by
  rw [labels]
  suffices ∀ l : List (Cut n), l.Nodup →
      (l.flatMap (fun i => [r false (tip (n:=n) i),r true (tip (n:=n) i)])).Nodup from
    this _ (List.nodup_finRange _)
  intro l h
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have m (j : Cut n) := (limits (n:=n) j).2.2.1
    have v (c : Bool) :
        r c (tip i) ∉ l.flatMap (fun j => [r false (tip (n:=n) j),r true (tip (n:=n) j)]) := by
      intro e
      obtain ⟨j,g,t⟩ := List.mem_flatMap.mp e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at t
      rcases t with t|t <;> exact a ((distinct_tips (u (m i) (m j) t).2).symm ▸ g)
    have ne : r false (tip i) ≠ r true (tip i) := fun e => Bool.false_ne_true (u (m i) (m i) e).1
    rw [List.flatMap_cons,List.cons_append,List.cons_append,List.nil_append,List.nodup_cons,
      List.mem_cons,List.nodup_cons]
    exact ⟨not_or.mpr ⟨ne,v false⟩,v true,ih b⟩

#print axioms fresh
end SaddleMount.TrianglePair.Wing.Zig
