import IntegerTriangleAssembly
import IntegerTriangleRear

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open TriangleTree.Deform Filter Topology

def tends (P : ℕ → Points I) (f : Site I → R) := ∀ x, Near (fun i => P i x) (f x)

def completed (P : ℕ → Points I) (i : Tag I) :=
  ∀ᶠ j in atTop, Record I (P j) i

theorem limit_step {f : Site I → R} (gen : General f) (t : Piece I)
    (P : ℕ → Points I) (h₀ : localStep I t)
    (m : completed I P ((half I).parent (tag I t))) (h₂ : tends I P f) :
    ∃ Q, tends I Q f ∧ completed I Q (tag I t) ∧
      ∀ i x, x ≠ pick I t → ∀ b, Q i (b,x) = P i (b,x) := by
  have found (i) : ∃ a b c d, Record I (P i) ((half I).parent (tag I t)) →
      (base I t (P i) a b c d).Valid := by
    by_cases u : Record I (P i) ((half I).parent (tag I t))
    · obtain ⟨a,b,c,d,v⟩ := adjacent I t (P i) h₀ u
      exact ⟨a,b,c,d,fun _ => v⟩
    exact ⟨0,0,0,0,fun h => (u h).elim⟩
  choose a b c d good using found
  let C := fun i => base I t (P i) (a i) (b i) (c i) (d i)
  let u := firstCover I t
  let A : Site I := (u,firstID I t)
  let B' : Site I := (u,secondID I t)
  let D : Site I := (!u,firstID I t)
  let E : Site I := (!u,secondID I t)
  let X : Site I := (u,pick I t)
  let Y : Site I := (!u,pick I t)
  let q := Tagged.quad f A B' D E
  have ok : ∀ᶠ i in atTop, (C i).Valid :=
    Filter.Eventually.mono m fun i h => good i h
  have tr : Tracks C q := ⟨h₂ A,h₂ B',h₂ D,h₂ E,ok⟩
  obtain ⟨a₁,a₂,a₃⟩ := separation I t
  have r : Regular q (f X) (f Y) :=
    ⟨general_triple gen a₁,general_triple gen a₂,general_triple gen a₃⟩
  obtain ⟨z,_,cert,near,_⟩ := pair_approx tr r
  let Q := fun i => addPair I t (P i) (C i) (z i)
  refine ⟨Q,?_,(ok.and cert).mono fun i v => next_record I t (P i) _ _ _ _ (z i) v.1 v.2,
    fun _ _ n _ => unaffected I n⟩
  rintro ⟨l,x⟩
  by_cases w : x = pick I t
  · subst x
    rcases (show l = u ∨ l = !u from by cases l <;> cases u <;> decide) with rfl|rfl
    · have e : (fun i => Q i (u,pick I t)) = fun i => (TrianglePair.front (C i) (z i)).point :=
        funext fun _ => by simp [Q,addPair,u]
      rw [e]
      exact near.2.1
    have e : (fun i => Q i (!u,pick I t)) = fun i => (TrianglePair.back (C i) (z i)).point :=
        funext fun _ => by simp [Q,addPair,u]
    rw [e]
    exact near.2.2.2.1
  have e : (fun i => Q i (l,x)) = fun i => P i (l,x) :=
    funext fun _ => unaffected I (e:=(l,x)) w
  rw [e]
  exact h₂ _

theorem grow_limit {f : Site I → R} (gen : General f)
    (s : Finset (Tag I)) (P : ℕ → Points I)
    (active₀ : ∀ i ∈ s, localStep I (piece I i))
    (order₀ : prefixBound I s)
    (done : ∀ i ∉ s, completed I P i)
    (near₀ : tends I P f) :
    ∃ Q, tends I Q f ∧ (∀ i, completed I Q i) ∧ ∀ l, fixes I s (P l) (Q l) := by
  by_cases non : s.Nonempty
  · obtain ⟨i,ii,low⟩ := Finset.exists_min_image s (half I).rank non
    let t := piece I i
    have id : tag I t = i := (numbering I).left_inv i
    have loc := active₀ i ii
    obtain ⟨nr,n,_⟩ := fresh I t loc
    have drop := (half I).drops _ nr
    have par : (half I).parent (tag I t) ∉ s := by
      intro j
      have a := low _ j
      rw [id] at drop a
      exact drop.not_ge a
    obtain ⟨R,cl,m,same⟩ := limit_step I gen t P loc (done _ par) near₀
    have keep (l) : fixes I s (P l) (R l) := by
      intro j jh x xj b
      apply same
      intro a
      have notin := (half I).fresh _ nr j
        (fun h => jh (by rwa [h,id])) (by rw [id]; exact order₀ i ii j jh)
      exact notin ((a.trans n) ▸ (show x ∈ (half I).corners j from xj) :
        (half I).tip (tag I t) ∈ (half I).corners j)
    have valid (j) (jh : j ∉ s.erase i) : completed I R j := by
      by_cases e : j = i
      · rwa [e,← id]
      have js : j ∉ s := fun a => jh (Finset.mem_erase.mpr ⟨e,a⟩)
      exact Filter.Eventually.mono (done _ js) fun l h => Record.transport I h (keep l j js)
    have next : prefixBound I (s.erase i) := by
      intro j jj l nl
      have js := (Finset.mem_erase.mp jj).2
      by_cases e : l = i
      · exact e.symm ▸ low j js
      exact order₀ _ js l (fun h => nl (Finset.mem_erase.mpr ⟨e,h⟩))
    obtain ⟨Q,u,v,w⟩ := grow_limit gen (s.erase i) R
      (fun j a => active₀ j (Finset.mem_of_mem_erase a)) next valid cl
    refine ⟨Q,u,v,fun l j h x y b => ?_⟩
    exact (w l j (fun e => h (Finset.mem_of_mem_erase e)) x y b).trans (keep l j h x y b)
  have z : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp non
  subst s
  exact ⟨P,near₀,fun i => done i (by simp),fun _ _ _ _ _ _ => rfl⟩
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem ii

#print axioms grow_limit

theorem general_limit {α : Type} [Fintype α] {q : ℕ → α → R} {f : α → R}
    (t : ∀ x, Tendsto (fun j => q j x) atTop (𝓝 (f x))) (g : General f) :
    ∀ᶠ j in atTop, General (q j) := by
  unfold General
  apply eventually_all.mpr
  rintro ⟨x,a,b,c⟩
  by_cases h : Four.distinct (x,a,b,c)
  · have lim := triple_limit ((t a).sub (t x)) ((t b).sub (t x)) ((t c).sub (t x))
    filter_upwards [lim.eventually_ne (general_triple g h)] with i hi _
    rw [Grid.four_eq]
    exact hi
  exact Eventually.of_forall fun _ e => (h e).elim

#print axioms general_limit

end TriangleTree.Book.Jacket.Repaired
end
