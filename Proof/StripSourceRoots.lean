import StripSourceSeed

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed FreeNet.Distributed.DividerSpine FreeNet.Distributed.Twelve
open EffectivePlane ExplicitNormal

variable {C : Chain} {s : ℝ} {k B m : ℕ} {a : Plane} {right : Bool} {A : Cuts C m}

def supportOffset (s : ℝ) : ℝ := (1/s^3) / Real.sqrt (len (Z s))
def rootBits (k : ℕ) := 24*(normalBits k+4)+112

theorem support_intercepts (right : Bool) (A : Cuts C m) (j : Fin m) (u : ℝ) :
    inner (mark s right A j u) (support s) = supportOffset s := by
  have e (x y : R) (r : ℝ) : inner x (r • y) = r * inner x y := by
    simp [inner]; ring
  rw [support,e,mark_plane,supportOffset]
  ring

def ApproxRoot (s : ℝ) (k B : ℕ) (a : Plane) : Prop :=
  dot a.1 a.1 = 1 ∧ planeBound B a ∧
  err (lift a.1) (support s) ≤ EffectivePlane.step (normalBits k+4)^2 ∧
  |(a.2:ℝ)-supportOffset s| ≤ EffectivePlane.step (normalBits k+4)

theorem Ready.root (g : Ready s right A k) : ∃ a, ApproxRoot s k (rootBits k) a := by
  have p : 1 ≤ len (Z s) := by simp only [len,Z,inner]; nlinarith [sq_nonneg (s^10)]
  have r : 1 ≤ Real.sqrt (len (Z s)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt p
  have bound : |supportOffset s| ≤ 2^k := by
    have z := one_div_pos.mpr (pow_pos g.2.1.pos 3)
    have f : 0 < Real.sqrt (len (Z s)) := Real.sqrt_pos_of_pos (plane_pos s)
    rw [supportOffset,abs_of_pos (div_pos z f)]
    exact (div_le_self z.le r).trans ((offset_limit g.2.1 g.1).trans g.2.2.1)
  obtain ⟨w,c,hw,ew,ec,bw,bc⟩ := free_plane (support_unit s) bound (normalBits k+4)
  refine ⟨(w,c),hw,⟨bw,bc.mono (by unfold rootBits normalBits; omega)⟩,ew,?_⟩
  exact (sq_le_sq₀ (abs_nonneg _) (step_pos _).le).mp (by rw [sq_abs]; exact ec)

def Starts (s : ℝ) (right : Bool) (A : Cuts C m) (k B : ℕ) (a n : Plane) : Prop :=
  dot n.1 n.1 = 1 ∧ dot n.1 a.1 = 0 ∧
  lineClose C s right (tolerance k) n ∧ planeBound (stripBits B k) n ∧
  ∀ bs : List Plane, bends 4 bs a → Traces s right A k bs a id → Seams s right A k bs a n

theorem Ready.starts (g : Ready s right A k) (root : ApproxRoot s k B a) :
    ∃ n, Starts s right A k B a n := by
  obtain ⟨n,hn,hp,hc,hb⟩ := tangent_strip g.2.1 g.1 g.2.2.1 right root.1 root.2.1.1 root.2.2.1
  exact ⟨n,hn,hp,hc,hb,fun _ v w => g.seams root.1 v w hn hp hc⟩

theorem actual_starts {n : ℕ} {I : SingleCut.Instance n} (Z : Scheme I) (extra : ℕ) :
    let S := explicit_scale I
    let k := shellBits (wire I) extra
    let s := sourceRadius (wire I)
    ∃ a l r, ApproxRoot s k (rootBits k) a ∧
      Starts s false (Z.rowCuts S) k (rootBits k) a l ∧
      Starts s true (Z.colCuts S) k (rootBits k) a r := by
  obtain ⟨u,v⟩ := both_rims Z extra
  obtain ⟨a,ha⟩ := u.root
  obtain ⟨l,hl⟩ := u.starts ha
  obtain ⟨r,hr⟩ := v.starts ha
  exact ⟨a,l,r,ha,hl,hr⟩

#print axioms actual_starts
#print axioms support_intercepts
end SaddleMount.Strip.Source
end
