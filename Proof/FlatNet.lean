import FlatReconstruct
import PanelTime

noncomputable section
namespace SaddleMount.TrianglePair.Flat
open ExplicitNormal EffectivePlane ExplicitFile
open ContinuousBlooming.Drawings
open scoped Classical

abbrev Row := List (V × R)
abbrev Net := List Row

structure Fits (l : Row) : Prop where
  plane : ∃ n, dot n n = 1 ∧ ∀ p ∈ l, ∀ q ∈ l, dot p.1 n = dot q.1 n
  flat : ∀ p ∈ l, p.2.2.2 = 0
  rigid : ∀ p ∈ l, ∀ q ∈ l, err p.2 q.2 = (distSq p.1 q.1 : ℝ)

def Known (l : Row) := ∀ p ∈ l, ∃ u, lift u = p.2

def Hinge (m l : Row) := ∃ a ∈ m, ∃ b ∈ m, a ∈ l ∧ b ∈ l ∧ b.1 ≠ a.1

theorem propagate {m l : Row} (seed : Known m) (meet : Hinge m l)
    (f : Fits l) : Known l := by
  obtain ⟨a,am,b,bm,al,bl,ne⟩ := meet
  obtain ⟨u,hu⟩ := seed a am
  obtain ⟨v,hv⟩ := seed b bm
  have uz := f.flat a al
  have vz := f.flat b bl
  rw [←hu] at uz
  rw [←hv] at vz
  obtain ⟨n,w,g⟩ := f.plane
  intro p hp
  have h : Face a.1 b.1 p.1 n := ⟨⟨w,g a al b bl⟩,⟨w,g a al p hp⟩⟩
  obtain ⟨_,_,e⟩ := third h ne u v p.2 (by simpa [lift] using uz) (by simpa [lift] using vz)
    (f.flat _ hp) (by rw [hu,hv]; exact f.rigid _ bl _ al)
    (by rw [hu]; exact f.rigid _ hp _ al) (by rw [hv]; exact f.rigid _ hp _ bl)
  exact ⟨_,e⟩

inductive Accessible (F : Net) (base : Row) : Row → Prop where
  | root : Accessible F base base
  | next {m l} : Accessible F base m → Hinge m l → l ∈ F → Accessible F base l

theorem rational {F : Net} {base : Row} (h : Known base) (g : ∀ l ∈ F, Fits l)
    (conn : ∀ l ∈ F, Accessible F base l) : ∀ l ∈ F, Known l := by
  intro l hl
  have d := conn l hl
  clear hl
  induction d with
  | root => exact h
  | next _ hinge mem ih => exact propagate ih hinge (g _ mem)

def unlift (p : R) : V :=
  if h : ∃ u, lift u = p then h.choose else 0

def asMesh (F : Net) : Mesh := F.map (List.map fun p => (p.1,unlift p.2))

def data (F : Net) : FiniteDrawing.Data (Fin F.length) :=
  fun i => ((F.get i).map fun p => (lift p.1,p.2)).toFinset

theorem mesh_ok {F : Net} (all : ∀ l ∈ F, Known l)
    (i : Fin (asMesh F).length) (j : Fin F.length) (eq : i.val = j.val) :
    meshData (asMesh F) i = data F j := by
  have h : (asMesh F).get i = (F.get j).map (fun p => (p.1,unlift p.2)) := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp [asMesh,eq]
  unfold meshData data
  rw [h,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have e := all _ (List.get_mem F j) p hp
  have f : lift (unlift p.2) = p.2 := by rw [unlift,dite_eq_left e]; exact e.choose_spec
  simp only [Function.comp_apply,unscaled]
  have a (x : V) : realVec 1 x = lift x := by simp [realVec,lift]
  rw [a,a,f]

theorem integer_net {F : Net} {base : Row} (seed : Known base)
    (g : ∀ l ∈ F, Fits l) (conn : ∀ l ∈ F, Accessible F base l) :
    ∃ f : Integer.File, ∀ r b, Integer.language r b (Integer.code f) ↔ feasible (data F) r b := by
  refine ⟨Integer.ofMesh (asMesh F),fun r b => ?_⟩
  rw [Integer.code_ofMesh,PairedInteger.rational_iff]
  exact same_rows (by simp [asMesh]) (mesh_ok (rational seed g conn))

#print axioms integer_net
end SaddleMount.TrianglePair.Flat
end
