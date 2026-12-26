import StripTopologyWings
import StripTopologySurround
noncomputable section
namespace PairedInteger.Strip.Topology.Track
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {m : ℕ} (J : SingleCut.Instance m)
open DividerSpine (before)

theorem junction (d : Bool) (i : Fin (groups J))
    (k : Fin (sideCount J (.inl (before d i)))) (l : Fin (sideCount J (.inl (some (d,i)))))
    (hk : k.val = (sides J (.inl (some (d,i)))).1)
    (hl : l.val = (sides J (.inl (some (d,i)))).2) :
    let W := view J (.inl (before d i))
    let V := view J (.inl (some (d,i)))
    Surround W V k l ∧ Surround V W l k := by
  intro W V
  let Z := build J
  let S := explicit_scale J
  let e := Paired.cut_location Z S d i
  have u := outgoing Z S d i
  rw [sides,Paired.cut_codes] at hk hl
  have w := coordinate (W:=W) e.1.choose k hk
  have v := coordinate (W:=V) e.2.choose l hl
  have p := w.1.trans e.1.choose_spec.1
  have q := w.2.trans e.1.choose_spec.2
  have g := v.1.trans e.2.choose_spec.1
  have r := v.2.trans e.2.choose_spec.2
  exact ⟨arrange (W:=W) (V:=V) k l p q g r u.1,arrange (W:=V) (V:=W) l k g r p q u.2⟩

#print axioms junction
end PairedInteger.Strip.Topology.Track
end
