import StripTopologyMap
import StripPositiveData
import StripPositiveClear

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set Complexity SaddleShell
open SaddleMount.Strip.Source (wire sourceRadius sourceBits stations station_count)
open SaddleMount.EffectivePlane (lift)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open FreeNet.Distributed.DividerTree (Support)
open ShellScale (tiny)
open ShellScale.Local (Chart Gauge Reserved Parameters capacity)
open ShellScale.Rational (TripleCost RailBound)

open ShellScale.Rational (base budget base_ge room rail_bound height_box)
open FreeNet.BitGrid (Height)
open SaddleMount.Strip.Positive (CoordsFit len_box)
open SaddleMount.DividerPose.Stability (Within)
open SaddleKin (point)

def bits (J : SingleCut.Instance m) := sourceBits (wire J) + (zeroFile J).length

def precision (J : SingleCut.Instance m) := ShellScale.Local.separation (bits J)

theorem precision_cost : Unary (fun w => ShellScale.Local.separation w.length) := by
  have t := Unary.length.add (Unary.const 1)
  have h := (Unary.const 100).mul (t.mul t)
  have u := ((h.add Unary.length).add (Unary.const 1000)).mul t
  have v := ((Unary.const 60).mul ((Unary.const 25000).mul u)).add (Unary.const 80)
  unfold ShellScale.Local.separation capacity ShellScale.Rational.budget base ShellScale.bits
  exact (gap_cost v).add (h.mul (Unary.const 47))

section
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem bits_time (a : Start s I) : Tally s (fun x => bits (I x)) :=
  a.width.sourceBits.add (Tally.length (zero_file a))

theorem precision_time (a : Start s I) : Tally s (fun x => precision (I x)) := by
  apply ((bits_time a).map precision_cost).change
  intro x
  simp only [Bridge.Emit.ones_length,precision]
end

theorem large_bits (n : ℕ) : n ≤ ShellScale.bits n := by
  unfold ShellScale.bits
  nlinarith

theorem chart_data (J : SingleCut.Instance m) :
    Uniform.Data (bits J) (build J) (explicit_scale J) := by
  let b := bits J
  let S := explicit_scale J
  let Z := build J
  have k : sourceBits (wire J) ≤ b := Nat.le_add_right _ _
  have u : stations (wire J) ≤ b := by
    apply le_trans _ k
    unfold sourceBits
    omega
  have r := station_count J
  have v : Height (base b) (sourceRadius (wire J)) :=
    (Height.one.div (Height.two.pow (sourceBits (wire J)))).mono (by have := base_ge b; omega)
  refine ⟨ShellScale.tiny_anti (k.trans (large_bits b)),?_,?_,?_⟩
  · intro i x
    have h : (zeroFile J).length ≤ 25000*budget b := by
      have t : (zeroFile J).length ≤ b := Nat.le_add_left _ _
      have := (base_ge b).trans (room b)
      omega
    obtain ⟨a,c,d⟩ := zero_vertices J i x
    exact ⟨a.mono h,c.mono h,d.mono h⟩
  · intro i
    exact ShellScale.Local.dial_parameters .left v
      (rail_bound S.left (s:=1) (by norm_num) (place_pos Z.rowKey i) (place_le Z.rowKey i)
        v Height.one ((place_le Z.rowKey i).trans (r.1.trans u)))
  intro i
  exact ShellScale.Local.dial_parameters .right v
    (rail_bound S.right (s:=-1) (by norm_num) (place_pos Z.colKey i) (place_le Z.colKey i)
      v Height.one.neg ((place_le Z.colKey i).trans (r.2.1.trans u)))

def box (J : SingleCut.Instance m) : ℝ := 2^(zeroFile J).length

theorem boxed (J : SingleCut.Instance m) (i : Tile J) (x : SaddlePolygon.Point)
    (hx : x ∈ (build J).zone (explicit_scale J) i) :
    Within (box J) (SaddleKin.point ((build J).spatial (explicit_scale J) 0 i x)) := by
  let Z := build J
  let S := explicit_scale J
  have h (j : (Z.sheet S 0 i).outline.Vertex) :
      Within (box J) (SaddleKin.point ((Z.sheet S 0 i).world j.val)) := by
    obtain ⟨a,b,c⟩ := zero_vertices J i j
    exact ⟨height_box a,height_box b,height_box c⟩
  have e : x ∈ (Z.sheet S 0 i).region := by rw [Z.region_eq]; exact hx
  have t := ShellScale.all_box (Z.sheet S 0 i) h x e
  rw [Z.world_eq] at t
  exact t

theorem dynamic_box (J : SingleCut.Instance m) (q : Blade J → ℝ) (i : Tile J)
    (x : SaddlePolygon.Point) (hx : x ∈ (build J).zone (explicit_scale J) i) :
    Within (5*box J) (SaddleKin.point ((build J).spatial (explicit_scale J) q i x)) := by
  let Z := build J
  let S := explicit_scale J
  rcases i with s|b
  · have h := boxed J (.inl s) x hx
    have u := h.mono (show box J ≤ 5*box J by linarith only [h.pos])
    simpa only [Scheme.spatial,Sum.elim_inl] using u
  obtain ⟨e,he⟩ := Z.attach_match S b
  obtain ⟨f,hf⟩ := Z.leaf_match S q b
  let A := Z.base S (Z.D.mount b)
  let Y := A.corner e false
  have uy : Y ∈ A.foot e := A.corner_mem e false
  have a : Y ∈ (Z.panelAt S 0 (.inl (Z.D.mount b))).front := A.on_front e uy
  have c : Y ∈ (Z.panelAt S q (.inr b)).front := by
    apply (Z.panelAt S q (.inr b)).on_front f
    rw [hf,←he]
    exact uy
  obtain ⟨z,hz,ez⟩ := (Z.front_iff S 0 _ Y).mp a
  obtain ⟨y,hy,ey⟩ := (Z.front_iff S q _ Y).mp c
  have w : Within (box J) (SaddleKin.point (Z.spatial S 0 (.inl (Z.D.mount b)) z)) :=
    boxed J _ z hz
  rw [ez,←ey] at w
  exact ShellScale.anchored (boxed J (.inr b) x hx) (boxed J (.inr b) y hy) w
    (ShellScale.spatial_rigid Z S (.inr b) q 0 x y)

theorem fit (J : SingleCut.Instance m) {M : ℝ} (h : 10*box J ≤ M) :
    CoordsFit (build J) (explicit_scale J) M := by
  intro q i x hx
  exact (len_box (dynamic_box J q i x hx)).trans (by linarith only [h])

#print axioms chart_data
#print axioms fit
#print axioms precision_time
end PairedInteger.Strip.Topology
end
