import LockCert
import Incidence
import ExtractDefs

noncomputable section
namespace SmallLock.Table
open SaddleShell FiniteDrawing ContinuousBlooming.Drawings.Integer
open Triangles (solid)
open scoped Classical
variable {n : ℕ} (T : Table n)

def sample (x : IX) : Sample := (T.P x.1,T.Q x.2)

def file : File := List.ofFn (fun i => (T.row i).map T.sample)

theorem size : (embed T.file).length = n := by simp [file,embed]

theorem entry_val (x : IX) : Binary.coords (entry (T.sample x)) = (toPt (T.P x.1),toPt (T.Q x.2)) := by
  simp only [Binary.coords,entry,Binary.point,vectorOf,ExplicitFile.literal_eval,sample,toPt]

theorem represented (i : Fin (embed T.file).length) :
    solid T.file i = ((T.row (i.cast T.size)).map (fun a => (toPt (T.P a.1),toPt (T.Q a.2)))).toFinset := by
  change ((embed T.file)[i.val].map Binary.coords).toFinset = _
  simp only [embed,file,
    List.getElem_map,List.getElem_ofFn,List.map_map,Function.comp_def,entry_val]
  rfl

theorem rowLen (i : Fin (embed T.file).length) :
    ((embed T.file).get i).length = (T.row (i.cast T.size)).length := by
  change (embed T.file)[i.val].length = _
  simp only [embed,file,List.getElem_map,List.getElem_ofFn,List.length_map]
  rfl

variable {α : Type} {D : Data α} {P : Fin 10 → Point} {Q : Fin 18 → Point} {r : α → List IX}

theorem here (h : ∀ i, D i = ((r i).map (fun a => (P a.1,Q a.2))).toFinset)
    (i : α) (a : Fin 10) (b : Fin 18) (u : (a,b) ∈ r i) : (P a,Q b) ∈ D i := by
  rw [h,List.mem_toFinset]
  exact List.mem_map.mpr ⟨_,u,rfl⟩

theorem three (h : ∀ i, D i = ((r i).map (fun a => (P a.1,Q a.2))).toFinset)
    (i : α) (a c e : Fin 10) (b d f : Fin 18) (u : r i = [(a,b),(c,d),(e,f)]) :
    D i = {(P a,Q b),(P c,Q d),(P e,Q f)} := by
  rw [h,u]
  simp only [List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil]
  rfl

theorem strip13 {D : Data (Fin 13)}
    (h : ∀ i, D i = ((rows13 i).map (fun a => (P a.1,Q a.2))).toFinset) :
    StripFaces D P Q 0 1 1 2 3 3 4 := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact three h _ 0 1 8 0 1 2 rfl
  · exact three h _ 2 3 7 4 5 3 rfl
  · exact three h _ 4 5 6 7 8 6 rfl
  all_goals exact here h _ _ _ (by decide +kernel)

theorem strip16 {D : Data (Fin 16)}
    (h : ∀ i, D i = ((rows16 i).map (fun a => (P a.1,Q a.2))).toFinset) :
    StripFaces D P Q 0 1 2 3 4 5 6 := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact three h _ 0 1 8 0 1 2 rfl
  · exact three h _ 2 3 7 4 5 3 rfl
  · exact three h _ 4 5 6 7 8 6 rfl
  all_goals exact here h _ _ _ (by decide +kernel)

end SmallLock.Table
