import FlatAlign

noncomputable section
namespace SaddleMount.TrianglePair.Flat
open SaddleShell ExplicitNormal EffectivePlane ExplicitFile FiniteDrawing
open ContinuousBlooming.Drawings
open scoped Classical

theorem align_edge {l : Row} (f : Fits l) {a b : V × R} (h : a ∈ l) (k : b ∈ l)
    (ne : b.1 ≠ a.1) : ∃ t : ℝ, Known (changeRow a.2 t l) := by
  obtain ⟨n,u,p⟩ := f.plane
  have ort : dot (b.1-a.1) n = 0 := by rw [dot_sub,p _ k _ h,sub_self]
  obtain ⟨w,flat,d⟩ := to_base u ort
  have z : (b.2-a.2).2.2 = 0 := by simp [f.flat _ k,f.flat _ h]
  have e : len (b.2-a.2) = (distSq b.1 a.1:ℝ) := f.rigid _ k _ h
  have nz : len (b.2-a.2) ≠ 0 := by
    rw [e]
    exact_mod_cast (positive (sub_ne_zero.mpr ne)).ne'
  obtain ⟨t,tq⟩ := turn_to (b.2-a.2) (lift w) z (by simp [lift,flat])
    (by rw [e,lift_len,d]; rfl) nz
  let A := (a.1,move a.2 0 t 4 a.2)
  let B := (b.1,move a.2 0 t 4 b.2)
  have seed : Known [A,B] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact ⟨0,by norm_num [A,move,lift,spin]⟩
    · exact ⟨w,by norm_num [B,move,tq]⟩
  exact ⟨t,propagate seed ⟨A,by simp,B,by simp,List.mem_map_of_mem (f:=fun v : V × R =>
    (v.1,move a.2 0 t 4 v.2)) h,List.mem_map_of_mem (f:=fun v : V × R =>
    (v.1,move a.2 0 t 4 v.2)) k,ne⟩ (f.change (f.flat _ h) t)⟩

theorem integer_development {F : Net} {l : Row} (root : l ∈ F)
    (edge : ∃ a ∈ l, ∃ b ∈ l, b.1 ≠ a.1) (fits : ∀ m ∈ F, Fits m)
    (conn : ∀ m ∈ F, Accessible F l m) :
    ∃ (a : R) (t : ℝ) (M : Mesh), a.2.2 = 0 ∧
      M.length = F.length ∧
      Nonempty (Change (data F) (meshData M) a 0 t) ∧
      ∀ r b, Integer.language r b (Integer.code (Integer.ofMesh M)) ↔ feasible (data F) r b := by
  obtain ⟨a,h,b,k,ne⟩ := edge
  obtain ⟨t,seed⟩ := align_edge (fits _ root) h k ne
  have z := (fits _ root).flat a h
  let G := F.map (changeRow a.2 t)
  have ok : ∀ m ∈ G, Fits m := by
    intro m hm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    exact (fits _ hs).change z t
  have whole : ∀ m ∈ G, Accessible G (changeRow a.2 t l) m := by
    intro m hm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    exact (conn _ hs).change a.2 t
  obtain ⟨c⟩ := sync F a.2 t
  have eq : G.length = (asMesh G).length := by simp [asMesh]
  let d : Change (data F) (meshData (asMesh G)) a.2 0 t :=
    ⟨c.e.trans (finCongr eq),fun i =>
      (mesh_ok (rational seed ok whole) _ (c.e i) rfl).trans (c.paired i)⟩
  refine ⟨a.2,t,asMesh G,z,by simp [G,asMesh],⟨d⟩,fun r b => ?_⟩
  rw [Integer.code_ofMesh,PairedInteger.rational_iff]
  exact d.equivalent.symm

#print axioms integer_development
end SaddleMount.TrianglePair.Flat
end
