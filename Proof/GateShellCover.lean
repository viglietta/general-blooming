import GateShellRim
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Shell
open SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FreeNet.Distributed.DividerTree (Panel Support)
open FreeNet.Distributed.DividerTree.Slabs (Edges Actual)
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {q : ℕ} {B : Type} {μ t η δ : ℝ} {m : B → Support q}

variable {T : Tree (Panel q B) μ t} (X : Actual m T)
    {p : Point} {r : Bool} {k l : Edges T}

variable (G : T.Physical) (s : T.Safe 0)
theorem trio {α : Type} {a b c d x y z : α} (u : a ≠ b) (v : a ≠ c) (w : b ≠ c)
    (i : a = x ∨ a = y ∨ a = z) (j : b = x ∨ b = y ∨ b = z)
    (k : c = x ∨ c = y ∨ c = z) (l : d = x ∨ d = y ∨ d = z) :
    d = a ∨ d = b ∨ d = c := by grind

theorem duo {α : Type} {a b c x y : α} (u : a ≠ b) (v : a ≠ c) (w : b ≠ c)
    (i : a = x ∨ a = y) (j : b = x ∨ b = y) (k : c = x ∨ c = y) : False := by grind

theorem occupied {i : Panel q B} {l : (T.plate i).Face}
    (h : p ∈ l.polygon) : T.occupied p i := by
  obtain ⟨P,h,e⟩ := h
  exact ⟨P,Plate.Face.within h,e⟩

include G s
theorem cover_three {i : Panel q B} {a b c : (T.plate i).Face}
    (u : X.name i a ≠ X.name i b) (v : X.name i a ≠ X.name i c)
    (w : X.name i b ≠ X.name i c)
    (hi : p ∈ a.polygon) (hj : p ∈ b.polygon) (hk : p ∈ c.polygon)
    (d : X.layout.Face) :
    p ∈ X.polygon d ↔ d = X.name i a ∨ d = X.name i a ∨ d = X.name i b ∨ d = X.name i c := by
  constructor
  · intro hd
    obtain ⟨j,e,x,rfl,hx,he⟩ := (X.contains p d).mp hd
    have h : p ∈ e.polygon := e.mem.mpr ⟨x,hx,he⟩
    have eq : i = j := by
      by_contra n
      obtain ⟨_,_,f⟩ := G.adjacent_pair X.labels s (occupied hi) (occupied h) n
      exact duo u v w (f a hi) (f b hj) (f c hk)
    subst j
    obtain ⟨P,_,rfl⟩ := occupied hi
    obtain ⟨_,_,_,f⟩ := (T.plate i).three (G.sized _) P
    have l : e = a ∨ e = b ∨ e = c := trio (fun d => u (d ▸ rfl)) (fun d => v (d ▸ rfl))
      (fun d => w (d ▸ rfl)) (f a hi) (f b hj) (f c hk) (f e h)
    rcases l with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr rfl))
  rintro (rfl|rfl|rfl|rfl) <;> rw [X.polygon_name] <;> assumption

theorem cover_four {a b c d : X.layout.Face} (u : a ≠ b) (v : a ≠ c) (w : b ≠ c)
    (x : a ≠ d) (y : b ≠ d) (z : c ≠ d)
    (ha : p ∈ X.polygon a) (hb : p ∈ X.polygon b)
    (hc : p ∈ X.polygon c) (hd : p ∈ X.polygon d)
    (e : X.layout.Face) : p ∈ X.polygon e ↔ e = a ∨ e = b ∨ e = c ∨ e = d := by
  obtain ⟨fin,cap⟩ := X.valence G s p
  have eq : ({a,b,c,d} : Set X.layout.Face) = {e | p ∈ X.polygon e} := by
    apply Set.eq_of_subset_of_ncard_le _ _ fin
    · rintro e (rfl|rfl|rfl|rfl) <;> assumption
    apply cap.trans
    rw [Set.ncard_insert_of_notMem (by simp [u,v,x]) (by simp),
      Set.ncard_insert_of_notMem (by simp [w,y]) (by simp),
      Set.ncard_insert_of_notMem (by simp [z]) (by simp),Set.ncard_singleton]
  exact Set.ext_iff.mp eq.symm e

end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
