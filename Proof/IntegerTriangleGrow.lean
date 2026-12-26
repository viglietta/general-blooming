import IntegerTriangleQuantize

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
open TriangleTree.Deform

variable {e B p h : ℕ} {f : Site I → R} {g : Points I}

def prefixBound (s : Finset (Tag I)) :=
  ∀ i ∈ s, ∀ j ∉ s, (half I).rank j ≤ (half I).rank i

def fixes (s : Finset (Tag I)) (P Q : Points I) :=
  ∀ i ∉ s, ∀ x ∈ ids I i, ∀ b, Q (b,x) = P (b,x)

theorem grow (g₀ : Grid.Robust e B p f g)
    (s : Finset (Tag I)) (P : Points I)
    (active₀ : ∀ i ∈ s, localStep I (piece I i))
    (order₀ : prefixBound I s)
    (done : ∀ i ∉ s, Record I P i)
    (near₀ : Close I P g (h+s.card*toll B p)) :
    ∃ Q, Close I Q g h ∧ (∀ i, Record I Q i) ∧ fixes I s P Q := by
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
    have z : s.card = (s.erase i).card + 1 := (Finset.card_erase_add_one ii).symm
    rw [z,Nat.succ_mul,← add_assoc] at near₀
    obtain ⟨R,cl,m,same⟩ := insert_close I t P loc (done _ par) g₀ near₀
    have keep : fixes I s P R := by
      intro j jh x xj b
      apply same
      intro a
      have notin := (half I).fresh _ nr j
        (fun h => jh (by rwa [h,id])) (by rw [id]; exact order₀ i ii j jh)
      exact notin ((a.trans n) ▸ (show x ∈ (half I).corners j from xj) :
        (half I).tip (tag I t) ∈ (half I).corners j)
    have valid (j) (jh : j ∉ s.erase i) : Record I R j := by
      by_cases e : j = i
      · rwa [e,← id]
      have js : j ∉ s := fun a => jh (Finset.mem_erase.mpr ⟨e,a⟩)
      exact Record.transport I (done _ js) (keep j js)
    have next : prefixBound I (s.erase i) := by
      intro j jj l nl
      have js := (Finset.mem_erase.mp jj).2
      by_cases e : l = i
      · exact e.symm ▸ low j js
      exact order₀ _ js l (fun h => nl (Finset.mem_erase.mpr ⟨e,h⟩))
    obtain ⟨Q,u,v,w⟩ := grow g₀ (s.erase i) R
      (fun j a => active₀ j (Finset.mem_of_mem_erase a)) next valid cl
    refine ⟨Q,u,v,fun j h x y b => ?_⟩
    exact (w j (fun e => h (Finset.mem_of_mem_erase e)) x y b).trans (keep j h x y b)
  have z : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp non
  subst s
  exact ⟨P,by simpa using near₀,fun i => done i (by simp),fun _ _ _ _ _ => rfl⟩
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem ii

#print axioms grow

end TriangleTree.Book.Jacket.Repaired
end
