import GridIndexedNCL
import PrecisionNCL

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Short.Writer
open Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing.Zig (Panel)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Complexity ConvexUnfolding PairedInteger PairedInteger.PathList
open scoped Classical
set_option maxHeartbeats 125000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (code Listed)
open Blade.Joint (Corner)
open Bridge.GateInit
open Development
open Bridge
variable {X : Type} {s : X → Word}
open TriangleTree.Deform

theorem preserved_aligned {k : ℕ} {I : SingleCut.Instance k} {P : Points I}
    {A H X Y U W : ℝ} {t c : ℚ}
    (a : Aligned I (lift ∘ P) A H X Y U W) (ord : A < H) (y : 0 < Y) (w : 0 < W)
    (hs : Real.sin (angle I) = t) (hc : Real.cos (angle I) = c) (unit : t^2+c^2=1) :
    Preserved I P Y W := by
  let lo := (P (false,lowID I)).1
  let hi := (P (false,highID I)).1
  let L := P (false,westID I)
  let R := P (false,eastID I)
  let q := c*L.2.1 + t*L.2.2
  have l := a.low
  have h := a.high
  have b := a.west
  have d := a.east
  rw [hc,hs] at b
  simp only [Function.comp_apply,lift,Prod.mk.injEq] at l h b d
  have hl : lo < hi := by
    have q : (lo:ℝ) < (hi:ℝ) := by rw [show (lo:ℝ) = A from l.1,show (hi:ℝ) = H from h.1]; exact ord
    exact_mod_cast q
  have r : (q:ℝ) = Y := by
    have u : (t:ℝ)^2+(c:ℝ)^2=1 := by exact_mod_cast unit
    simp only [q,L,Rat.cast_add,Rat.cast_mul,b.2.1,b.2.2]
    linear_combination Y*u
  refine ⟨t,c,lo,hi,L.1,q,R.1,R.2.1,hs,hc,hl,?_,?_,?_,?_,?_,?_⟩
  · rw [r]; exact mul_pos y y
  · change 0 < ((P (false,eastID I)).2.1:ℝ) * W
    rw [d.2.1]; exact mul_pos w w
  · exact Prod.ext rfl (Prod.ext (Rat.cast_eq_zero.mp l.2.1) (Rat.cast_eq_zero.mp l.2.2))
  · exact Prod.ext rfl (Prod.ext (Rat.cast_eq_zero.mp h.2.1) (Rat.cast_eq_zero.mp h.2.2))
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · apply Rat.cast_injective (α:=ℝ)
      simp only [inPage,Rat.cast_mul,r,b.2.1]
    apply Rat.cast_injective (α:=ℝ)
    simp only [inPage,Rat.cast_mul,r,b.2.2]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact (one_mul _).symm
  exact (Rat.cast_eq_zero.mp d.2.2).trans (zero_mul _).symm

namespace Source
variable (v : Source)

theorem rescale : lift ∘ v.vertex =
    (fun i => (v.dilation:ℝ)⁻¹ • lift (v.solution (jobs v.I) i)) := by
  funext i
  ext <;> simp [vertex,PairedInteger.Anchored.restore,lift]

theorem near (i : Site v.I)
    (z : dist (lift (v.solution (jobs v.I) i)) ((hub v.I).boost v.input i) < step v.e) :
    dist (lift (v.vertex i)) (lift (v.input i)) ≤ step v.e := by
  have d : 0 < (v.dilation:ℝ) := by exact_mod_cast v.positive
  have a : (v.dilation:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast v.positive)
  have b : lift (v.vertex i) = (v.dilation:ℝ)⁻¹ • lift (v.solution (jobs v.I) i) :=
    congrFun v.rescale i
  rw [b,dist_eq_norm,show (v.dilation:ℝ)⁻¹ • lift (v.solution (jobs v.I) i) - lift (v.input i) =
      (v.dilation:ℝ)⁻¹ • (lift (v.solution (jobs v.I) i) - (v.dilation:ℝ) • lift (v.input i)) by
        rw [smul_sub,inv_smul_smul₀ d.ne'],norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr d),←dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg a).trans z.le

theorem exact_marked
    (fixed : ∀ i, marked v.I i → v.solution (jobs v.I) (false,i) = v.grid (false,i))
    (mark : ∀ i, marked v.I i → v.grid (false,i) = (v.dilation:ℚ) • v.input (false,i))
    (i : Identifier v.I) (a : marked v.I i) : v.vertex (false,i) = v.input (false,i) := by
  have d : 0 < (v.dilation:ℚ) := by exact_mod_cast v.positive
  rw [vertex,PairedInteger.Anchored.restore,fixed _ a,mark _ a,inv_smul_smul₀ d.ne']

theorem alignment {A H X Y U W : ℝ} (a : Aligned v.I (lift ∘ v.input) A H X Y U W)
    (z : ∀ i, marked v.I i → v.vertex (false,i) = v.input (false,i)) :
    Aligned v.I (lift ∘ v.vertex) A H X Y U W := by
  have left (x) (b : x ∈ ({lowID v.I,highID v.I,westID v.I} : Set _)) :=
    z x (show marked v.I x from ⟨false,by rw [left_labels]; exact b⟩)
  have right : marked v.I (eastID v.I) := ⟨true,by rw [right_labels]; exact .inr (.inr rfl)⟩
  exact ⟨(congrArg lift (left _ (.inl rfl))).trans a.low,
    (congrArg lift (left _ (.inr (.inl rfl)))).trans a.high,
    (congrArg lift (left _ (.inr (.inr rfl)))).trans a.west,
    (congrArg lift (z _ right)).trans a.east⟩

theorem restore_face {k : ℕ} {I : SingleCut.Instance k} {q : Points I} {n : V} {i : Skin I}
    (a : (indexed I q i n).Valid q) (D : ℕ) :
    let r := PairedInteger.Anchored.restore D q
    (indexed I r i n).Valid r := by
  intro r
  exact ⟨rfl,rfl,rfl,face_scaled a.2.2.2 (D:ℚ)⁻¹⟩

theorem budget : allowance v.I v.B v.p (accuracy v.e v.B v.p) ≤ v.bits := by
  unfold bits
  exact le_rfl

theorem prepared (q : Grid.Robust (v.e+1) v.B v.p ((hub v.I).boost v.input) v.grid)
    (t : Stance v.I v.grid v.west v.east) :
    let Q := output v.I v.grid v.bits v.west v.east (jobs v.I)
    let N := normal v.I v.grid v.bits v.west v.east
    (∀ w, (indexed v.I Q w (N w)).Valid Q) ∧ General (lift ∘ Q) ∧
      (∀ i, dist (lift (Q i)) ((hub v.I).boost v.input i) < step v.e) ∧
      (∀ i, marked v.I i → Q (false,i) = v.grid (false,i)) ∧ FileFor (roster v.I Q N) Q :=
  Short.complete v.I (g:=v.grid) (h:=v.e) (B:=v.B) (p:=v.p)
    (K:=v.bits) q t v.budget (jobs_all v.I)

theorem solution_eq : output v.I v.grid v.bits v.west v.east = v.solution := rfl

theorem direction_eq : normal v.I v.grid v.bits v.west v.east = v.direction := rfl

theorem transferred (q : Grid.Robust (v.e+1) v.B v.p ((hub v.I).boost v.input) v.grid)
    (t : Stance v.I v.grid v.west v.east) :
    let Q := v.solution (jobs v.I)
    let N := v.direction
    (∀ w, (indexed v.I Q w (N w)).Valid Q) ∧ General (lift ∘ Q) ∧
      (∀ i, dist (lift (Q i)) ((hub v.I).boost v.input i) < step v.e) ∧
      (∀ i, marked v.I i → Q (false,i) = v.grid (false,i)) ∧ FileFor (roster v.I Q N) Q := by
  rw [← v.solution_eq,← v.direction_eq]
  exact v.prepared q t

theorem restored (a : ∀ i, (indexed v.I (v.solution (jobs v.I)) i (v.direction i)).Valid
    (v.solution (jobs v.I))) : ∀ i, (indexed v.I v.vertex i (v.direction i)).Valid v.vertex :=
  fun i => restore_face (q:=v.solution (jobs v.I)) (n:=v.direction i) (i:=i) (a i) v.dilation

theorem general (a : General (lift ∘ v.solution (jobs v.I))) : General (lift ∘ v.vertex) := by
  have d : 0 < (v.dilation:ℝ) := by exact_mod_cast v.positive
  rw [v.rescale]
  exact scaled _ (P:=v.solution (jobs v.I)) a _ (inv_pos.mpr d)

theorem finished (q : Grid.Robust (v.e+1) v.B v.p ((hub v.I).boost v.input) v.grid)
    (t : Stance v.I v.grid v.west v.east)
    (mark : ∀ i, marked v.I i → v.grid (false,i) = (v.dilation:ℚ) • v.input (false,i)) :
    General (lift ∘ v.vertex) ∧
    (∀ i, dist (lift (v.vertex i)) (lift (v.input i)) ≤ step v.e) ∧
    (∀ i, marked v.I i → v.vertex (false,i) = v.input (false,i)) ∧
    (∀ i, (indexed v.I v.vertex i (v.direction i)).Valid v.vertex) := by
  have e := v.transferred q t
  exact ⟨v.general e.2.1,fun i => v.near i (e.2.2.1 i),v.exact_marked e.2.2.2.1 mark,v.restored e.1⟩

theorem correct (f : NumericInput.Geometry v.I v.input v.e v.west v.east) :
    Realized v.I v.vertex ∧ (∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved v.I v.vertex Y W) ∧
      (∀ i, (indexed v.I v.vertex i (v.direction i)).Valid v.vertex) := by
  obtain ⟨⟨⟨A,H,X,Y,U,W,ord,y,w,a⟩,localModel⟩,s,c,hs,hc,unit,t,r⟩ := f
  have inj : Function.Injective (fun i => (v.r i).val) := Fin.val_injective.comp v.r.injective
  obtain ⟨q,p,mark⟩ := indexed_grid v.I a ord y.ne' w.ne' inj (fun i => (v.r i).isLt) v.extent (v.e+1)
  have t' : Stance v.I v.grid v.west v.east := by
    rw [t,r]; exact p s c hs hc unit
  obtain ⟨g,z,a',rows⟩ := v.finished q t' mark
  have align := v.alignment a a'
  have b : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved v.I v.vertex Y W :=
    ⟨Y,W,y,w,preserved_aligned align ord y w hs hc unit⟩
  exact ⟨localModel _ g b z,b,rows⟩

#print axioms correct
end Source
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
