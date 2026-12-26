import PolygonRoot

noncomputable section
namespace SaddlePolygon.Root
open FreeNet Boundary
variable {E V : Type} [Fintype E] [Fintype V]

theorem turn_bridge (v : Point) :
    turn (tip (E:=E) (V:=V) none false) (tip (E:=E) (V:=V) none true) v =
      T E V/10 * (v.1+v.2+17*T E V/10) := by
  simp [turn,tip,point]
  ring

theorem turn_pin (i : Pin E V) (v : Point) :
    turn (tip (some i) false) (tip (some i) true) v =
      F i (xy (side i) v).2 - (xy (side i) v).1 := by
  cases e : side i <;> simp [turn,tip,point,e,xy,F,SaddleKin.Chain.F,SaddleKin.line] <;> ring

theorem on_line {l : Label E V} {v : Point} (hv : v ∈ piece l) :
    turn (tip l false) (tip l true) v = 0 := by
  obtain ⟨u,_,rfl⟩ := (piece_iff l v).mp hv
  rw [point_mix,turn_mix (by ring : 1-u+u=1),turn1,turn2]
  ring

theorem strict {l k : Label E V} (ne : l ≠ k) {v : Point} (hv : v ∈ piece k) :
    0 < turn (tip l false) (tip l true) v := by
  cases l with
  | some i =>
    rw [turn_pin,sub_pos]
    cases k with
    | some j => exact mark_other (i:=i) (j:=j) (fun e => ne (congrArg some e)) hv
    | none => exact mark_spare i hv
  | none =>
    cases k with
    | none => exact False.elim (ne rfl)
    | some i =>
      have hs := spare_exposed E V
      have h : -17*T E V/10 < v.1+v.2 := by
        refine lt_of_le_of_ne (hs.1 v (incl _ hv)) ?_
        intro eq
        have mem : v ∈ spare (T E V) := hs.2 ▸
          (show v ∈ {x ∈ root E V | x.1+x.2 = -17*T E V/10} from ⟨incl _ hv,eq.symm⟩)
        have h := mark_spare i mem
        exact h.ne hv.1
      rw [turn_bridge]
      exact mul_pos (div_pos (T_pos _ _) (by norm_num)) (by linarith)

theorem disjoint {l k : Label E V} (ne : l ≠ k) : Disjoint (piece l) (piece k) :=
  Set.disjoint_left.mpr (fun _ hl hk => (strict ne hk).ne' (on_line hl))

theorem distinct (l : Label E V) : tip l false ≠ tip l true := by
  cases l with
  | none =>
    intro e
    have h := congrArg Prod.fst e
    simp [tip,point] at h
    linarith [T_pos E V]
  | some i =>
    intro e
    cases hs : side i
    · have h := congrArg Prod.snd e
      simp [tip,point,hs] at h
      linarith
    · have h := congrArg Prod.fst e
      simp [tip,point,hs] at h
      linarith

theorem injective : Function.Injective (generator (E:=E) (V:=V)) := by
  rintro ⟨l,b⟩ ⟨k,c⟩ e
  change tip l b = tip k c at e
  by_cases h : l = k
  · subst k
    cases b <;> cases c
    · rfl
    · exact False.elim (distinct l e)
    · exact False.elim (distinct l e.symm)
    · rfl
  · exact False.elim (Set.disjoint_left.mp (disjoint h) (tip_mem l b) (e.symm ▸ tip_mem k c))

theorem triangle_interior {K : Set Point} (hK : Convex ℝ K)
    {a b c : Point} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (h : 0 < turn a b c) :
    (interior K).Nonempty := by
  let S := {x | 0 < turn b c x ∧ 0 < turn c a x ∧ 0 < turn a b x}
  have sub : S ⊆ K := fun _ h' => triangle hK ha hb hc h h'.1.le h'.2.1.le h'.2.2.le
  have op : IsOpen S := by
    have o (p q : Point) : IsOpen {x | 0 < turn p q x} :=
      isOpen_lt continuous_const (by unfold turn; fun_prop)
    exact (o b c).inter ((o c a).inter (o a b))
  refine ⟨((a.1+b.1+c.1)/3,(a.2+b.2+c.2)/3),interior_maximal sub op ?_⟩
  simp only [S,Set.mem_ofPred_eq,turn]
  unfold turn at h
  exact ⟨by linarith,by linarith,by linarith⟩

theorem full (E V : Type) [Fintype E] [Fintype V] : (interior (root E V)).Nonempty := by
  let p : Label E V := some (.inl .s)
  exact triangle_interior (convex_convexHull _ _) (tip_root none false) (tip_root none true)
    (tip_root p false) (strict (show none ≠ p by simp [p]) (tip_mem _ _))

#print axioms SaddlePolygon.Root.injective
#print axioms SaddlePolygon.Root.full

end SaddlePolygon.Root
