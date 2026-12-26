import SolverFanValencePolygon
import SolverTreeCoverage

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

open Book.Jacket Book.Jacket.Casing Book.Clear.Order.Layout
open Blade.Joint (Corner)
open Fill (hubs rays)
variable {n : ℕ}

theorem decode_page {d : SaddleKin.Side} (h : 0 < n) {i : Tile d n}
    {x : Fin (2*n+3+1)} (a : x ∈ range (node (hubs d h) i)) : x.val ∈ Page.vertices i := by
  obtain ⟨p,q,r⟩ := valid h i
  obtain ⟨(_|_|_),rfl⟩ := a
  · exact .inl (Fill.index_value (p.le.trans (q.le.trans (by omega))))
  · exact .inr (.inl (Fill.index_value (q.le.trans (by omega))))
  exact .inr (.inr (Fill.index_value (j:=(indices i).c) (by omega)))

theorem clean_page (d : SaddleKin.Side) (h : 0 < n) : Clean (polygon (hubs d h)) := by
  apply clean_polygon (by omega)
  · intro x y e i j k a b c
    by_cases l : i = j
    · exact .inl l
    exact .inr (Page.at_most_two h i j k _ _ (fun t => e (Fin.ext t))
      ⟨decode_page h a.1,decode_page h b.1⟩ ⟨decode_page h a.2,decode_page h b.2⟩
      (decode_page h c.1) (decode_page h c.2) l)
  intro i j k a b u v
  have f : (k+1).val = Page.next n k.val := by
    have t : k = Fin.last (2*n+3) ↔ k.val = 2*n+3 := Fin.ext_iff
    simp only [Fin.val_add_one,t,Page.next]
  apply Page.unique (x:=k.val) h
  · rw [Page.includes,← f]
    exact ⟨decode_page h a,decode_page h b⟩
  rw [Page.includes,← f]
  exact ⟨decode_page h u,decode_page h v⟩

theorem ray_member {i : Fin (n+1)} {x : Fin (n+2+1)} (a : x ∈ range (Node.ray i)) :
    x.val = 0 ∨ x.val = i.val+1 ∨ x.val = i.val+2 := by
  obtain ⟨(_|_|_),rfl⟩ := a
  · exact .inl (congrArg Fin.val (Node.ray_zero i))
  · exact .inr (.inl (Node.ray_one i))
  exact .inr (.inr (Node.ray_two i))

theorem unique_ray {i : Fin (n+1)} {k : Fin (n+2+1)}
    (a : k ∈ range (Node.ray i)) (b : k+1 ∈ range (Node.ray i)) :
    (k.val = 0 ∧ i.val = 0) ∨ (k.val = n+2 ∧ i.val = n) ∨
      (k.val ≠ 0 ∧ k.val ≠ n+2 ∧ k.val = i.val+1) := by
  have x := ray_member a
  have y := ray_member b
  have t : k = Fin.last (n+2) ↔ k.val = n+2 := Fin.ext_iff
  by_cases z : k = Fin.last (n+2)
  · have m := t.mp z
    omega
  have m : k.val ≠ n+2 := mt t.mpr z
  rw [Fin.val_add_one,ite_eq_right z] at y
  omega

theorem clean_ray (n : ℕ) : Clean (polygon (rays (n:=n+2) (by omega))) := by
  apply clean_polygon (by omega)
  · intro x y e i j k a b c
    have u := ray_member (i:=i) (x:=x) a.1
    have v := ray_member (i:=j) (x:=x) b.1
    have w := ray_member (i:=k) (x:=x) c.1
    have p := ray_member (i:=i) (x:=y) a.2
    have q := ray_member (i:=j) (x:=y) b.2
    have r := ray_member (i:=k) (x:=y) c.2
    omega
  intro i j k p q u v
  have a := unique_ray (i:=i) (k:=k) p q
  have b := unique_ray (i:=j) (k:=k) u v
  omega

#print axioms clean_page
#print axioms clean_ray
end TriangleTree.Growth.Valence
