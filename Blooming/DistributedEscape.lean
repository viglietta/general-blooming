import DistributedBoxes
noncomputable section
namespace FreeNet.Distributed
open Relation
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] (G : Network E V) (j₀ : V) (key : E)

omit [FreeNet.SerialTag E] [FreeNet.SerialTag V] in
theorem start_in {a : E → Bool} (ha : G.legal a) : Interior (start G a) := by
  refine ⟨?_,?_,by simp [start]⟩
  · rintro (i|_); exact lt_of_le_of_lt (enc_bound a i) (by norm_num); simp [start]
  · rintro (j|_); exact lt_of_le_of_lt (G.initial ha j).1 (by norm_num); simp [start]

theorem exit_positive {p : Room E V} (h : misses G j₀ key p)
    (hc : ClosedBox p) (hout : ¬Interior p) : 1 < bits p key := by
  have Lb (l : L (X E V)) : |readL p l| ≤ 4 := (pair_bounds hc.1 hc.2.1 hc.2.2 l .g).1
  have Rb (r : R (Y E V)) : |readR p r| ≤ 4 := (pair_bounds hc.1 hc.2.1 hc.2.2 .s r).2
  have left (l : L (X E V)) (u v : R (Y E V))
      (eu : rect G j₀ key l u = some (top,full)) (ev : rect G j₀ key l v = some (bot,full)) :
      |readL p l| < 4 := by
    have a := h l u
    have b := h l v
    rw [eu] at a
    rw [ev] at b
    exact Walls.strict ⟨box_top.mp a,box_bot.mp b⟩ (Lb l) (Rb u) (Rb v)
  have right (r : R (Y E V)) (u v : L (X E V))
      (eu : rect G j₀ key u r = some (full,top)) (ev : rect G j₀ key v r = some (full,bot)) :
      |readR p r| < 4 := by
    have a := h u r
    have b := h v r
    rw [eu] at a
    rw [ev] at b
    exact Walls.strict ⟨box_rtop.mp a,box_rbot.mp b⟩ (Rb r) (Lb u) (Lb v)
  have ge : p.2 .g = 4 := by
    by_contra ne
    apply hout
    refine ⟨?_,?_,?_⟩
    · rintro (i|⟨k,c⟩)
      · let l := index (V:=V) (.inl i)
        apply left (.x (.inl i)) (.b (.inr (l,false))) (.b (.inr (l,true))) <;> simp [rect,l,wall]
      · by_cases e : k.val = 0
        · apply left (.x (.inr (k,c))) .p .q <;> simp [rect,e]
        let l : Index E V := ⟨k.val-1,by omega⟩
        have en : k.val = l.val + 1 := by dsimp [l]; omega
        have ne' : k ≠ l := by intro eq; rw [eq] at en; omega
        apply left (.x (.inr (k,c))) (.b (.inr (l,false))) (.b (.inr (l,true))) <;>
          simp [rect,ne',en,wall]
    · rintro (j|⟨k,c⟩)
      · let l := index (E:=E) (.inr j)
        apply right (.b (.inl j)) (.x (.inr (l,false))) (.x (.inr (l,true))) <;> simp [rect,l,wall]
      · apply right (.b (.inr (k,c))) (.x (.inr (k,false))) (.x (.inr (k,true))) <;>
          simp [rect,wall]
    · let l : Index E V := Fin.last (last E V)
      intro k
      cases k
      · apply left .s .g (.b (.inl j₀)) <;> simp [rect]
      · apply left .t .g (.b (.inl j₀)) <;> simp [rect]
      · exact left .u .p .q rfl rfl
      · apply left .v (.b (.inr (l,false))) (.b (.inr (l,true))) <;> simp [rect,l,wall]
      · apply left .w (.b (.inr (l,false))) (.b (.inr (l,true))) <;> simp [rect,l,wall]
      · have neg : p.2 .g = -4 → 4 < |p.2 .u| := box_rbot.mp (h .u .g)
        exact Walls.strict ⟨fun e => (ne e).elim,neg⟩ (hc.2.2 _) (hc.2.2 .u) (hc.2.2 .u)
      · exact right .p .s .t rfl rfl
      · exact right .q .s .t rfl rfl
  have d := h (.x (.inl key)) .g
  simp only [rect,ite_true] at d
  exact box_go.mp d ge (hc.1 _)

variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
theorem escape {a : E → Bool}
    (hsim : ∀ j, (G.gate j).simple)
    (cert : ∀ {b}, ReflTransGen (Flip G.legal) a b → b key = true →
       ReflTransGen (Flip G.legal) a (fun _ => true))
    {p : T → Room E V} (hc : Continuous p)
    {D U : Set T} (hd : IsClosed D) (hu : IsOpen U) (sub : U ⊆ D)
    (box : ∀ t ∈ D, ClosedBox (p t))
    (edge : ∀ t ∈ D, t ∉ U → ¬ Interior (p t))
    (ok : ∀ t ∈ D, misses G j₀ key (p t))
    {s t : T} (hs : s ∈ D) (ha : Completes (bits (p s)) a) (ht : t ∉ U) :
    Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  classical
  let P := Relation.ReflTransGen (Flip G.legal) a
  let Q := fun b => ¬ P b
  let x : E → T → ℝ := fun i r => bits (p r) i
  have hx : ∀ i, Continuous (x i) := by intro i; unfold x bits; fun_prop
  have cover : Set.univ ⊆ (D ∩ covered x P) ∪ (Uᶜ ∪ covered x Q) := by
    intro r _
    by_cases hr : r ∈ U
    · let b := fun i => decide (0 < x i r)
      have hb : Completes (fun i => x i r) b := by
        intro i
        exact ⟨fun hp => by simp [b,hp], fun hn => by simp [b,hn.not_gt]⟩
      by_cases h : P b
      · exact .inl ⟨sub hr,b,h,hb⟩
      · exact .inr (.inr ⟨b,h,hb⟩)
    · exact .inr (.inl hr)
  obtain ⟨r,_,⟨hr,b,hb,cb⟩,alt⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_univ _ _
      (hd.inter (closed_covered x hx P)) (hu.isClosed_compl.union (closed_covered x hx Q))
      cover ⟨s,Set.mem_univ _,hs,a,Relation.ReflTransGen.refl,ha⟩
      ⟨t,Set.mem_univ _,.inl ht⟩
  have safe := safe_bits G j₀ key hsim (ok r hr) (box r hr)
  rcases alt with outside | ⟨c,bad,cc⟩
  · have pos := exit_positive G j₀ key (ok r hr) (box r hr) (edge r hr outside)
    exact cert hb ((cb key).1 (show 0 < bits (p r) key by linarith))
  · exact (bad (Relation.ReflTransGen.trans hb (cube safe cb cc))).elim

theorem necessity {a : E → Bool}
    (hsim : ∀ j, (G.gate j).simple)
    (cert : ∀ {b}, ReflTransGen (Flip G.legal) a b → b key = true →
       ReflTransGen (Flip G.legal) a (fun _ => true)) (ha : G.legal a)
    (path : JoinedIn {r | ClosedBox r → misses G j₀ key r} (start G a) Network.released) :
    Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  obtain ⟨p,hp⟩ := path
  refine escape G j₀ key (s := 0) (t := 1) hsim cert p.continuous
    (box_closed p.continuous) (inside_open p.continuous)
    (fun _ h => Interior.closed h) (fun _ h => h) (fun _ _ h => h)
    (fun r => hp r) ?_ ?_ ?_
  · change ClosedBox (p 0)
    rw [p.source]
    exact (start_in G ha).closed
  · rw [p.source]
    exact enc_done a
  · change ¬Interior (p 1)
    rw [p.target]
    intro h
    have := h.2.2 Aux.g
    norm_num [Network.released] at this

#print axioms necessity
end FreeNet.Distributed
