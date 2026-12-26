import DividerSpineSides
import DividerSpineMount

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open DividerSpine
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D) {u v : ℝ}
    {p : DividerTree.Support (groups I)} {j : ℕ}

def label (connector : Bool) : Blade I → Facet
  | .inl l => if connector then .join false (Z.rowNum l-1) else .rail false (Z.rowNum l-1)
  | .inr k => if connector then .join true (Z.colNum k-1) else .rail true (Z.colNum k-1)

def localBlades (p : DividerTree.Support (groups I)) : Finset (Blade I) :=
  Finset.univ.filter (fun b => Z.D.mount b = p)

def names (p : DividerTree.Support (groups I)) : Finset Facet :=
  (Z.localBlades p).image (Z.label false) ∪
  (Z.localBlades p).image (Z.label true) ∪ extras (Z.rowCuts S) (Z.colCuts S) p

theorem named {b : Blade I} (h : p = Z.D.mount b) (c : Bool) :
    Z.label c b ∈ Z.names S p := by
  have hb : b ∈ Z.localBlades p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩
  apply Finset.mem_union_left
  cases c
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)

theorem extra {e : Facet} (h : e ∈ extras (Z.rowCuts S) (Z.colCuts S) p) :
    e ∈ Z.names S p := Finset.mem_union_right _ h

theorem count (p : DividerTree.Support (groups I)) : (Z.names S p).card ≤ 12 := by
  have f : (Z.localBlades p).card = DividerTree.load Z.D.mount p := by
    rw [DividerTree.load,Fintype.card_subtype]
    rfl
  have cap : (Z.names S p).card ≤ DividerTree.load Z.D.mount p + DividerTree.load Z.D.mount p +
      (extras (Z.rowCuts S) (Z.colCuts S) p).card := by
    unfold names
    rw [← f]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) (le_refl _))
  rcases p with _|⟨s,i⟩
  · have h := extras_hub (Z.rowCuts S) (Z.colCuts S)
    rw [Z.D.hub_load] at cap
    omega
  · have h := extras_count (Z.rowCuts S) (Z.colCuts S) s i
    have b := (Z.D.group_load (s,i)).2
    omega

theorem row_number (hj : j ≤ S.leftChain.n) : ∃ l, Z.rowNum l = j+1 := by
  change j ≤ Fintype.card (Row I) - 1 at hj
  have h := Fintype.card_pos_iff.mpr (show Nonempty (Row I) from ⟨.s⟩)
  exact all_places Z.row_inj _ (by omega) (by omega)

theorem col_number (hj : j ≤ S.rightChain.n) : ∃ k, Z.colNum k = j+1 := by
  change j ≤ Fintype.card (Col I) - 1 at hj
  have h := Fintype.card_pos_iff.mpr (show Nonempty (Col I) from ⟨.g⟩)
  exact all_places Z.col_inj _ (by omega) (by omega)

theorem row_named (h : Z.panel S p u v) (hj : j ≤ S.leftChain.n)
    (e : -S.leftChain.T*v = S.leftChain.rail j u) : Facet.rail false j ∈ Z.names S p := by
  obtain ⟨l,hl⟩ := Z.row_number S hj
  have a := (S.leftChain.attach_frame S.rightChain hj).mp ⟨h.1,e⟩
  have b := (Z.row_owner S l (u:=u) (v:=v) (by simpa only [hl,Nat.add_sub_cancel] using a)).mp h
  simpa [label,hl] using Z.named S (b:=.inl l) b false

theorem col_named (h : Z.panel S p u v) (hj : j ≤ S.rightChain.n)
    (e : -S.rightChain.T*u = S.rightChain.rail j v) : Facet.rail true j ∈ Z.names S p := by
  obtain ⟨k,hk⟩ := Z.col_number S hj
  have a := (S.rightChain.attach_frame S.leftChain hj).mp
    ⟨(S.leftChain.flip S.rightChain S.width_eq).mp h.1,e⟩
  have b := (Z.col_owner S k (u:=u) (v:=v) (by simpa only [hk,Nat.add_sub_cancel] using a)).mp h
  simpa [label,hk] using Z.named S (b:=.inr k) b false

theorem row_join (h : Z.panel S p u v) (hj : j < S.leftChain.n)
    (e : -S.leftChain.T*v = S.leftChain.join j u) : Facet.join false j ∈ Z.names S p := by
  have a := (S.leftChain.join_frame S.rightChain hj).mp ⟨h.1,e⟩
  have z := right_zero _ _ h (connector_near hj a)
  rcases (Z.rowCuts S).connector_layer hj h.2.1 (index_bound _ _) a with g|⟨i,t,f⟩
  · obtain ⟨l,hl⟩ := Z.row_number S hj.le
    have b : p = Z.D.mount (.inl l) := by
      apply index_ext
      · apply compare_index
        intro i
        have hi := Z.row_after l i
        rw [hl,Nat.add_sub_cancel] at hi
        exact (g i).trans hi.symm
      · rw [z]
        rcases Z.D.left_chain l with t|⟨i,t⟩ <;> rw [t] <;> rfl
    simpa [label,hl] using Z.named S (b:=.inl l) b true
  · have b : p = some (false,i) := index_ext t z
    apply Z.extra S
    rw [b,← f]
    simp [extras]

theorem col_join (h : Z.panel S p u v) (hj : j < S.rightChain.n)
    (e : -S.rightChain.T*u = S.rightChain.join j v) : Facet.join true j ∈ Z.names S p := by
  have a := (S.rightChain.join_frame S.leftChain hj).mp
    ⟨(S.leftChain.flip S.rightChain S.width_eq).mp h.1,e⟩
  have z := left_zero _ _ h (connector_near hj a)
  rcases (Z.colCuts S).connector_layer hj h.2.2 (index_bound _ _) a with g|⟨i,t,f⟩
  · obtain ⟨k,hk⟩ := Z.col_number S hj.le
    have b : p = Z.D.mount (.inr k) := by
      apply index_ext
      · rw [z]
        rcases Z.D.right_chain k with t|⟨i,t⟩ <;> rw [t] <;> rfl
      · apply compare_index
        intro i
        have hi := Z.col_after k i
        rw [hk,Nat.add_sub_cancel] at hi
        exact (g i).trans hi.symm
    simpa [label,hk] using Z.named S (b:=.inr k) b true
  · have b : p = some (true,i) := index_ext z t
    apply Z.extra S
    rw [b,← f]
    simp [extras]

theorem row_divider (h : Z.panel S p u v) (i : Fin (groups I)) (e : (Z.rowCuts S).gap i u v = 0) :
    Facet.cut false i.val ∈ Z.names S p := by
  have f := (Z.rowCuts S).seam_layer h.1.1 h.2.1 (index_bound _ _) e
  have g := (Z.rowCuts S).seam h.1.1 e
  have z := right_zero _ _ h (by linarith [((Z.rowCuts S).home (i:=i) h.1.1 g.2).2])
  apply Z.extra S
  rcases p with _|⟨_|_,j⟩ <;> simp [extras,DividerSpine.index] at f z ⊢ <;> omega

theorem col_divider (h : Z.panel S p u v) (i : Fin (groups I)) (e : (Z.colCuts S).gap i v u = 0) :
    Facet.cut true i.val ∈ Z.names S p := by
  have f := (Z.colCuts S).seam_layer h.1.2.1 h.2.2 (index_bound _ _) e
  have g := (Z.colCuts S).seam h.1.2.1 e
  have z := left_zero _ _ h (by linarith [((Z.colCuts S).home (i:=i) h.1.2.1 g.2).2])
  apply Z.extra S
  rcases p with _|⟨_|_,j⟩ <;> simp [extras,DividerSpine.index] at f z ⊢ <;> omega

theorem active_named (h : Z.panel S p u v) {e : Facet}
    (he : Active (Z.rowCuts S) (Z.colCuts S) u v e) : e ∈ Z.names S p := by
  rcases e with ⟨_|_,i⟩|⟨_|_,i⟩|⟨_|_⟩|⟨_|_,i⟩|_|_
  · exact Z.row_named S h he.1 he.2
  · exact Z.col_named S h he.1 he.2
  · exact Z.row_join S h he.1 he.2
  · exact Z.col_join S h he.1 he.2
  · have a := ((S.leftChain.rim_exact S.rightChain he).mp h.1).1
    have z := right_zero _ _ h (by linarith [h.1.2.2.2])
    apply Z.extra S
    rcases p with _|⟨_|_,j⟩ <;> simp [extras,DividerSpine.index] at z ⊢
  · have a := ((S.rightChain.rim_exact S.leftChain he).mp
      ((S.leftChain.flip S.rightChain S.width_eq).mp h.1)).1
    have z := left_zero _ _ h (by linarith [h.1.2.2.2])
    apply Z.extra S
    rcases p with _|⟨_|_,j⟩ <;> simp [extras,DividerSpine.index] at z ⊢
  · obtain ⟨a,rfl,f⟩ := he
    exact Z.row_divider S h a f
  · obtain ⟨a,rfl,f⟩ := he
    exact Z.col_divider S h a f
  · apply Z.extra S
    rw [hub_bridge _ _ h he]
    simp [extras]
  · apply Z.extra S
    rw [hub_long _ _ S.width_eq h he]
    simp [extras]

theorem twelve_lines (p : DividerTree.Support (groups I)) :
    ∃ lines : Finset Facet, lines.card ≤ 12 ∧
      ∀ u v, Z.panel S p u v → ∀ e, Active (Z.rowCuts S) (Z.colCuts S) u v e → e ∈ lines :=
  ⟨Z.names S p,Z.count S p,fun _ _ h _ => Z.active_named S h⟩

#print axioms twelve_lines
end FreeNet.Distributed.Twelve.Scheme
