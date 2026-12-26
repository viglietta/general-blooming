import StripPositivePair
import StripPositiveReady
import StripTopologyMargin

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell.DividerMotion
open SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {d m : ℕ} {J : SingleCut.Instance m} {i : Tile J}
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.Strip.Positive
open SaddleShell (Placement)

def outer (J : SingleCut.Instance m) (i j : Tile J) (e : (build J).link i j) :
    Fin (sideCount J i) :=
  ⟨(sides J j).1,index_bound ⟨(parent_iff.mp e).1,.inl ⟨(parent_iff.mp e).2,rfl⟩⟩⟩

def inner (J : SingleCut.Instance m) (i j : Tile J) (e : (build J).link i j) :
    Fin (sideCount J j) :=
  ⟨(sides J j).2,index_bound ⟨(parent_iff.mp e).1,.inr ⟨rfl,rfl⟩⟩⟩

structure Pattern (J : SingleCut.Instance m) where
  rim : ∀ i, Cycle (sideCount J i)
  frame : Tile J → Placement
  joint : Tile J → Joint
  matching : ∀ i j, ∀ e : (build J).link i j, Cycle.Join
    (rim i) (frame i) (outer J i j e) (rim j) (frame j) (inner J i j e) (joint j)

namespace Pattern
variable (P : Pattern J) {ε M : ℝ}

def assembly : Assembly J where
  surface i := (P.rim i).original (P.frame i)
  cyclic i := Cycle.order i (P.rim i) (P.frame i)
  joint := P.joint
  pair i j h := (P.matching i j h).pair
  parentSide i j h := congrArg Fin.val ((P.rim i).edge_addr (P.frame i) (outer J i j h))
  childSide i j h := congrArg Fin.val ((P.rim j).edge_addr (P.frame j) (inner J i j h))

def located (ε : ℝ) :=
  ∀ i k, close ε ((P.rim i).spatial (P.frame i) k) (reference J i k)

theorem locatedAt (h : P.located ε) (i : Tile J) : Located J i (P.assembly.surface i) ε := by
  refine ⟨(P.rim i).tag (P.frame i),fun k => ?_⟩
  change close ε (((P.rim i).original (P.frame i)).corner k false) _
  rw [(P.rim i).tag_read (P.frame i) k]
  exact h i _

theorem near (h : P.located ε) : P.assembly.cornersNear ε := by
  intro i k
  obtain ⟨f,u⟩ := P.locatedAt h i
  exact ⟨(f k).val,u k⟩

theorem side_first (i : Tile J) (k : Fin (sideCount J i)) :
    (P.assembly.cyclic i).addr ((P.rim i).edge (P.frame i) k) = k :=
  (P.rim i).edge_addr (P.frame i) k

theorem order_iff (i : Tile J) (k : (P.assembly.surface i).Edge) (j : Fin (sideCount J i)) :
    (P.assembly.cyclic i).addr k = j ↔ k = (P.rim i).edge (P.frame i) j :=
  ⟨fun h => (P.assembly.cyclic i).addr.injective (h.trans (P.side_first _ j).symm),
    fun e => e.symm ▸ P.side_first i j⟩

theorem aligned (h : P.located ε)
    (B : Setup (build J) (explicit_scale J) ε M)
    (ax : ∀ j, j ≠ Scheme.root J → (P.joint j).frame = (B.F j).basis)
    (b : ∀ j, j ≠ Scheme.root J → (P.joint j).start = B.base j)
    (g : ∀ x, (B.F (Scheme.root J)).basis ((P.frame (Scheme.root J)).f x) =
      SaddleShell.bridgeCoordinates ((P.assembly.surface (Scheme.root J)).side P.assembly.rootEdge) x) :
    P.assembly.Aligned B :=
  ⟨ax,b,P.assembly.traced (P.near h),g⟩

#print axioms assembly
#print axioms aligned
end Pattern
end PairedInteger.Strip.Topology
end
