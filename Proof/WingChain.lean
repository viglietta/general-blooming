import WingStep

namespace SaddleMount.TrianglePair.Wing
open ExplicitNormal EffectivePlane Approx Approx.Quant Approx.Grid TriangleTree.Deform

variable {α : Type} {e B p k K : ℕ} {g : α → V} {f : α → R}

def Window.leads (w v : Window α) :=
  v.a = w.x ∧ v.b = w.a ∧ v.x = w.c ∧ v.d = w.y ∧ v.f = w.d ∧ v.y = w.l

def Indexed : List (Window α) → Prop
  | [] => True
  | w::ws => w.Proper ∧ (∀ v t, ws = v::t → w.leads v) ∧ Indexed ws

def Finished (g : α → V) (K k : ℕ) (s : Boundary) : List (Window α) → Prop
  | [] => True
  | w :: ws => Completed w g K k s ∧ Finished g K k (w.exit g K s) ws

theorem Completed.reduce {s : Boundary} {w : Window α} {m : ℕ}
    (h : Completed w g K m s) (v : k ≤ m) : Completed w g K k s :=
  ⟨h.front,h.rear,h.off.lower v,h.along.lower v⟩

theorem advance_all (z : Robust e B p f g) (ws : List (Window α)) (j : Indexed ws)
    {s : Boundary} (hp : k + ws.length * rate B p ≤ K)
    (start : ∀ w ts, ws = w::ts → Acc (k + ws.length * rate B p) s (w.starting g) ∧ w.edge g s K) :
    Finished g K k s ws := by
  induction ws generalizing s with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨h,seam,ok⟩ := j
    obtain ⟨a,b⟩ := start w ws rfl
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc] at hp a
    have c := completes z h a b hp
    refine ⟨c.reduce (by omega),ih ok (by omega) ?_⟩
    intro v ts eq
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := seam v ts eq
    unfold Window.edge Window.starting
    rw [h₁,h₂,h₃,h₄,h₅,h₆]
    exact ⟨c.along,c.along.2.2.2.2.front,c.along.2.2.2.2.back⟩

def fold (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α)) :=
  ws.foldl (fun t w => w.exit g K t) s

theorem fold_eq (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α)) :
    ((fold g K s ws).a,(fold g K s ws).c) = (ws.map (shot g K)).foldl shoot (s.a,s.c) := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,List.foldl_cons,← show _ = shoot (s.a,s.c) (shot g K w) from
      (rfl : ((w.exit g K s).a,(w.exit g K s).c) = _),← ih]
    rfl

theorem long_chain (g : α → V) (K : ℕ) (s : Boundary) (ws : List (Window α))
    (small : ∀ i, Bound k (g i)) (init : s.Small k) :
    let n := shotSize k K
    let j := 3*k + ws.length * charge n
    Bound j (fold g K s ws).a ∧ Bound (3*k + ws.length * charge (j+n)) (fold g K s ws).c := by
  have b : ∀ t ∈ ws.map (shot g K), Shot.Small (shotSize k K) t := by
    intro t h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact shot_small _ _ small
  have e := run_small (v:=(s.a,s.c)) _ b (Develop.start init.1) (Develop.start init.2.2.1)
  rw [← fold_eq,List.length_map] at e
  exact ⟨e.1.bound,e.2.bound⟩

#print axioms advance_all
#print axioms long_chain
end SaddleMount.TrianglePair.Wing
