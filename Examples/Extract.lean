import ExtractInterior
import ExtractPlane
import StripMoving

noncomputable section
namespace SmallLock
open ContinuousBlooming.Drawings.Integer
open Extraction SaddleShell
open scoped Classical

set_option maxHeartbeats 650000

private theorem same_plane {R S U B V C X Y : Point} (hne : X ≠ Y)
    (hR : sqDist R X = sqDist R Y) (hS : sqDist S X = sqDist S Y)
    (hU : sqDist U X = sqDist U Y) (hB : sqDist B X = sqDist B Y)
    (hV : sqDist V X = sqDist V Y) (hC : sqDist C X = sqDist C Y) :
    PlanarFace {R,S,U,B,V,C} := by
  refine ⟨X,Y,hne,?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem three_face_collision {α : Type} {D : FiniteDrawing.Data α}
    (P : Fin 10 → Point) (Q : Fin 18 → Point) (d : ℝ) (hd : 0 < d)
    (shape : Gate.Surface D) (f0 f1 f2 f3 f4 f5 f6 : α)
    (h : StripFaces D P Q f0 f1 f2 f3 f4 f5 f6)
    (init : StripStart P d) (N : Flattening D) :
    N.Collision f0 f3 ∨ N.Collision f3 f6 ∨ N.Collision f0 f6 := by
  by_contra bad
  have n03 : ¬ N.Collision f0 f3 := fun c => bad (.inl c)
  have n63 : ¬ N.Collision f6 f3 := fun c => bad (.inr (.inl c.flip))
  have n06 : ¬ N.Collision f0 f6 := fun c => bad (.inr (.inr c))
  obtain ⟨i,hi,j,hj,hstart⟩ := init
  let a := d⁻¹
  have ha : a ≠ 0 := inv_ne_zero hd.ne'
  have p00 : (P 0,Q 0) ∈ D f0 := by simp [h.face0]
  have p01 : (P 1,Q 1) ∈ D f0 := by simp [h.face0]
  have p08 : (P 8,Q 2) ∈ D f0 := by simp [h.face0]
  have p32 : (P 2,Q 4) ∈ D f3 := by simp [h.face3]
  have p33 : (P 3,Q 5) ∈ D f3 := by simp [h.face3]
  have p37 : (P 7,Q 3) ∈ D f3 := by simp [h.face3]
  have p64 : (P 4,Q 7) ∈ D f6 := by simp [h.face6]
  have p65 : (P 5,Q 8) ∈ D f6 := by simp [h.face6]
  have p66 : (P 6,Q 6) ∈ D f6 := by simp [h.face6]
  have c0 : Corners D f0 (P 8) (P 1) (P 0) := by
    intro w hw
    simp only [h.face0, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  have c3 : Corners D f3 (P 7) (P 2) (P 3) := by
    intro w hw
    simp only [h.face3, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  have c6 : Corners D f6 (P 6) (P 4) (P 5) := by
    intro w hw
    simp only [h.face6, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  have o3 := traced N a p37
  have p3 := traced N a p32
  have q3 := traced N a p33
  have r3 := o3.mix p3 hi
  have s3 := o3.mix q3 hj
  have u0 := traced N a p08
  have b0 := traced N a p01
  have l0 := traced N a p00
  have v6 := traced N a p66
  have b6 := traced N a p64
  have l6 := traced N a p65
  have o1 := o3.carry p37 h.p17
  have o2 := o3.carry p37 h.p27
  have o4 := o3.carry p37 h.p47
  have o5 := o3.carry p37 h.p57
  have r2 := o2.mix (p3.carry p32 h.p22) hi
  have s4 := o4.mix (q3.carry p33 h.p43) hj
  have u2 := u0.carry p08 h.p28
  have v4 := v6.carry p66 h.p46
  have b1 := b0.carry p01 h.p11
  have b5 := b6.carry p64 h.p54
  refine tracks_lock hstart (o := trace N a f3 (P 7))
    (r := fun t => mix3 (trace N a f3 (P 7) t) (trace N a f3 (P 2) t) i)
    (s := fun t => mix3 (trace N a f3 (P 7) t) (trace N a f3 (P 3) t) j)
    (u := trace N a f0 (P 8)) (b := trace N a f0 (P 1)) (l := trace N a f0 (P 0))
    (v := trace N a f6 (P 6)) (c := trace N a f6 (P 4)) (k := trace N a f6 (P 5)) ?_
  refine ⟨o3.cont,r3.cont,s3.cont,u0.cont,b0.cont,l0.cont,v6.cont,b6.cont,l6.cont,
    o3.start,r3.start.trans (scale_mix _ _ _ _),s3.start.trans (scale_mix _ _ _ _),
    u0.start,b0.start,l0.start,v6.start,b6.start,l6.start,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    simpa only [scale_mix] using s3.dist r3 t ht
  · intro t ht
    simpa only [scale_mix] using o3.dist r3 t ht
  · intro t ht
    simpa only [scale_mix] using s3.dist o3 t ht
  · intro t ht
    refine ⟨?_,o2.dist u2 t ht,b0.dist u0 t ht,o1.dist b1 t ht,u0.dist l0 t ht,b0.dist l0 t ht⟩
    simpa only [scale_mix] using r2.dist u2 t ht
  · intro t ht
    refine ⟨?_,o4.dist v4 t ht,b6.dist v6 t ht,o5.dist b5 t ht,v6.dist l6 t ht,b6.dist l6 t ht⟩
    simpa only [scale_mix] using s4.dist v4 t ht
  · intro t ht x hx y hy m hm
    exact ((u0.mix b0 hx).mix l0 hy).separate (r3.mix s3 hm) ha n03
      (c0.tip shape u0.mem b0.mem l0.mem hx hy)
      (c3.mid shape o3.mem p3.mem q3.mem hi hj hm) t ht
  · intro t ht x hx y hy m hm
    exact ((v6.mix b6 hx).mix l6 hy).separate (r3.mix s3 hm) ha n63
      (c6.tip shape v6.mem b6.mem l6.mem hx hy)
      (c3.mid shape o3.mem p3.mem q3.mem hi hj hm) t ht
  · intro t ht x hx y hy m hm n hn
    exact ((u0.mix b0 hx).mix l0 hy).separate ((v6.mix b6 hm).mix l6 hn) ha n06
      (c0.tip shape u0.mem b0.mem l0.mem hx hy)
      (c6.tip shape v6.mem b6.mem l6.mem hm hn) t ht
  · obtain ⟨X,Y,hne,plane⟩ := N.scaled_plane ha
    exact same_plane hne
      (bisector_mix (plane f3 (P 7,Q 3) p37) (plane f3 (P 2,Q 4) p32) i)
      (bisector_mix (plane f3 (P 7,Q 3) p37) (plane f3 (P 3,Q 5) p33) j)
      (plane f0 (P 8,Q 2) p08) (plane f0 (P 1,Q 1) p01)
      (plane f6 (P 6,Q 6) p66) (plane f6 (P 4,Q 7) p64)

theorem locked {α : Type} {D : FiniteDrawing.Data α}
    (P : Fin 10 → Point) (Q : Fin 18 → Point) (d : ℝ) (hd : 0 < d)
    (shape : Gate.Surface D) (flat : ∀ i, ∀ x ∈ D i, x.2.2.2 = 0)
    (f0 f1 f2 f3 f4 f5 f6 : α) (h : StripFaces D P Q f0 f1 f2 f3 f4 f5 f6)
    (init : StripStart P d) (rule : ContactPolicy) : ¬ Nonempty (FiniteDrawing.Motion D rule) := by
  rintro ⟨M⟩
  rcases three_face_collision P Q d hd shape f0 f1 f2 f3 f4 f5 f6 h init
    (Flattening.ofMotion M flat) with c | c | c
  · exact Flattening.no_collision M flat h.n03 c
  · exact Flattening.no_collision M flat h.n36 c
  · exact Flattening.no_collision M flat h.n06 c

end SmallLock

