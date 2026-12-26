import DistributedSchedule
import DistributedEscape
import DistributedSource

noncomputable section
namespace FreeNet.Distributed
open Relation SaddleMount
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] (G : Network E V) (j₀ : V) (key : E)

def insertBoard (x : Board E V) : Room E V :=
  ((Sum.elim x.1 (fun _ => 0),Sum.elim x.2 (fun _ => 0)),fun _ => 0)

theorem core_clear (hs : ∀ j, (G.gate j).simple) {x : Board E V} (hx : x ∈ G.core) :
    insertBoard x ∈ clear G j₀ key := by
  have hl (i : L (X E V)) : |readL (insertBoard x) i| ≤ 2 := by
    rcases i with (i|i)|_|_|_|_|_
    · exact hx.1 _
    all_goals norm_num [readL,insertBoard]
  have hr (j : R (Y E V)) : |readR (insertBoard x) j| ≤ 2 := by
    rcases j with (j|j)|_|_|_
    · exact (hx.2 j).1
    all_goals norm_num [readR,insertBoard]
  refine clearance G j₀ key hs _ (fun i => ⟨(abs_le.mp (hl i)).1,by linarith [(abs_le.mp (hl i)).2]⟩)
    (fun j => ⟨(abs_le.mp (hr j)).1,by linarith [(abs_le.mp (hr j)).2]⟩)
    (fun _ j _ => .inl (abs_le.mp (hr j)).2)
    (fun i _ _ => .inl (abs_le.mp (hl i)).2) (.inl (by norm_num [insertBoard])) ?_
  exact fun j => Gate.mono (hx.2 j).2 (fun _ hi => .inl hi.ge)

theorem internal (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    {a b : E → Bool} (ha : G.legal a) (h : ReflTransGen (Flip G.legal) a b) :
    JoinedIn (clear G j₀ key) (start G a) (start G b) := by
  obtain ⟨p,ok⟩ := G.lift_path hp ha h
  have hc : Continuous (fun t => insertBoard (p t)) := by
    unfold insertBoard
    apply Continuous.prodMk
    · apply Continuous.prodMk <;> apply continuous_pi <;> rintro (i|i) <;> simp <;> fun_prop
    · exact continuous_const
  exact ⟨⟨⟨_,hc⟩,by simp; rfl,by simp; rfl⟩,fun t => core_clear G j₀ key hs (ok t)⟩

theorem enough (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    {a : E → Bool} (ha : G.legal a) (h : ReflTransGen (Flip G.legal) a (fun _ => true)) :
    JoinedIn (clear G j₀ key) (start G a) Network.released := by
  have goal : G.legal fun _ => true := by
    cases h with
    | refl => exact ha
    | tail _ e => exact e.2.1
  exact (internal G j₀ key hs hp ha h).trans (open_path G j₀ key hs goal)

theorem signal_iff (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    {a : E → Bool} (ha : G.legal a)
    (cert : ∀ {b}, ReflTransGen (Flip G.legal) a b → b key = true →
       ReflTransGen (Flip G.legal) a (fun _ => true)) (S : Set (Room E V))
    (lo : clear G j₀ key ⊆ S) (hi : ∀ r ∈ S, ClosedBox r → misses G j₀ key r) :
    JoinedIn S (start G a) Network.released ↔ ReflTransGen (Flip G.legal) a (fun _ => true) :=
  ⟨fun h => necessity G j₀ key hs cert ha (h.mono (fun _ hr => hi _ hr)),
   fun h => (enough G j₀ key hs hp ha h).mono lo⟩

theorem margin {r : Room E V}
    (hr : r ∈ clear G j₀ key) {l : L (X E V)} {k : R (Y E V)} {A B : Band}
    (e : rect G j₀ key l k = some (A,B)) :
    1/2 ≤ max (A.dist 1 (readL r l)) (B.dist 1 (readR r k)) := by
  classical
  by_contra! fail
  obtain ⟨x,ax,hx⟩ := snap (max_lt_iff.mp fail).1
  obtain ⟨y,by',hy⟩ := snap (max_lt_iff.mp fail).2
  let f := fun i => if i = l then x else readL r i
  let g := fun j => if j = k then y else readR r j
  have hn : Near r (bundle f g) := by
    apply bundle_near
    · intro i
      by_cases h : i = l
      · simpa [f,h] using hx
      · norm_num [f,h]
    · intro j
      by_cases h : j = k
      · simpa [g,h] using hy
      · norm_num [g,h]
  have m := hr.2 _ hn l k
  rw [bundle_L,bundle_R] at m
  exact m A B e (by simpa [f]) (by simpa [g])

open Source.Marked
variable {n : ℕ} (I : SingleCut.Instance n)

theorem table_iff :
    let N := ForkRelay.net (net I)
    let j := Sum.inl (selector I)
    let k := Distributed.key I
    let a := ForkRelay.copy (net I) (Source.Marked.start I)
    ∀ S, clear N j k ⊆ S → (∀ r ∈ S, ClosedBox r → misses N j k r) →
      (JoinedIn S (start N a) Network.released ↔ I.canReverse) := by
  intro N j k a S lo hi
  exact (signal_iff N j k (ForkRelay.simple (net I) (gates I))
    (ForkRelay.protectedOR (net I) (protected_or_net I))
    (ForkRelay.legal (net I) (initial I)) (key_complete I) S lo hi).trans
      ((ForkRelay.reach_iff (net I) _ (fun _ => true)).trans (Source.Marked.reach_iff I))

#print axioms table_iff
#print axioms margin
end FreeNet.Distributed
