import FiniteSnap
import GridStability

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open ExplicitNormal EffectivePlane TriangleTree.Deform Quant

namespace Tagged
variable {α : Type}

def keys : Tagged α → List α
  | .tip => []
  | .fork x y l r => x :: y :: (l.keys ++ r.keys)

def points (s : Boundary) : Tagged α → Instructions → List (α × V)
  | .tip, _ => []
  | .fork x y l r, .node z P Q =>
    (x,(front s z).point) :: (y,(back s z).point) ::
      (l.points (childA s z) P ++ r.points (childB s z) Q)
  | _, _ => []

def built (s : Boundary) (h : α → V) : Tagged α → Instructions → Prop
  | .tip, .stop => s.Valid
  | .fork x y l r, .node z P Q => Certified s z ∧
    (front s z).point = h x ∧ (back s z).point = h y ∧
    l.built (childA s z) h P ∧ r.built (childB s z) h Q
  | _, _ => False

variable {s : Boundary} {f : α → R} {k : ℕ} {ε : ℝ} {t : Tagged α} {P : Instructions}

theorem point_labels (u : Realizes s ε k (t.read f) P) :
    (t.points s P).map Prod.fst = t.keys := by
  induction t generalizing s P with
  | tip => cases P <;> rfl
  | fork x y l r L R =>
    cases P with
    | stop => contradiction
    | node z A B =>
      obtain ⟨_,_,_,_,a,b⟩ := u
      simp only [points,keys,List.map_cons,List.map_append,L a,R b]

theorem point_close (u : Realizes s ε k (t.read f) P) :
    ∀ w ∈ t.points s P, dist (lift w.2) (f w.1) < ε := by
  induction t generalizing s P with
  | tip => cases P <;> simp [points]
  | fork x y l r L R =>
    cases P with
    | stop => contradiction
    | node z A B =>
      obtain ⟨_,_,a,b,m,n⟩ := u
      intro w hw
      simp only [points,List.mem_cons,List.mem_append] at hw
      rcases hw with rfl|rfl|h|h
      · exact a
      · exact b
      · exact L m w h
      · exact R n w h

theorem assembled (u : Realizes s ε k (t.read f) P) (h : α → V)
    (v : ∀ w ∈ t.points s P, w.2 = h w.1) : built s h t P := by
  induction t generalizing s P with
  | tip => cases P <;> exact u
  | fork x y l r L R =>
    cases P with
    | stop => contradiction
    | node z A B =>
      obtain ⟨_,c,_,_,m,n⟩ := u
      rw [points] at v
      exact ⟨c,v _ (by exact List.mem_cons_self ..),
        v _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        L m (fun w hw => v w (by simp [hw])),R n (fun w hw => v w (by simp [hw]))⟩

theorem traced (u : Realizes s ε k (t.read f) P) :
    ∀ w ∈ t.points s P,
      ∃ ts : List (Request × Bool), ts.length ≤ depth (t.read f) ∧
        (∀ i ∈ ts, i.1.Small k) ∧ (w.2 = (trail s ts).b ∨ w.2 = (trail s ts).d) := by
  induction t generalizing s P with
  | tip => cases P <;> simp [points]
  | fork x y l r L R =>
    cases P with
    | stop => contradiction
    | node z A B =>
      obtain ⟨a,_,_,_,m,n⟩ := u
      intro w hw
      simp only [read,depth]
      simp only [points,List.mem_cons,List.mem_append] at hw
      rcases hw with rfl|rfl|h|h
      · exact ⟨[(z,true)],by simp,by simpa using a,Or.inl rfl⟩
      · exact ⟨[(z,true)],by simp,by simpa using a,Or.inr rfl⟩
      · obtain ⟨ts,d,k,e⟩ := L m w h
        refine ⟨(z,true)::ts,by rw [List.length_cons]; omega,?_,e⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · exact a
        exact k _ h
      · obtain ⟨ts,d,k,e⟩ := R n w h
        refine ⟨(z,false)::ts,by rw [List.length_cons]; omega,?_,e⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · exact a
        exact k _ h

#print axioms traced
#print axioms assembled
end Tagged
end SaddleMount.TrianglePair.Approx
end
