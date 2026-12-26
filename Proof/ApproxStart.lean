import ApproxEdge
import ApproxMeet
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open Filter Topology ExplicitNormal EffectivePlane

namespace Initial

theorem perpendicular_one (a : R) : ∃ u : R, len u = 1 ∧ inner a u = 0 := by
  let x : R := (a.2.1,-a.1,0)
  by_cases eq : x = 0
  · have h := congrArg (fun t : R => t.2.1) eq
    have ha : a.1 = 0 := by simpa [x] using h
    exact ⟨(1,0,0),by norm_num [len,inner],by simp [inner,ha]⟩
  obtain ⟨s,_,h⟩ := scale_unit eq
  exact ⟨_,h,by simp [x,inner]; ring⟩

theorem lagrange (a b c : R) :
    inner (crossR a b) (crossR a c) = len a * inner b c - inner a c * inner b a := by
  simp only [len,inner,crossR]
  ring

theorem perpendicular_two (a b : R) (ha : len a = 1) :
    ∃ v : R, len v = 1 ∧ inner a v = 0 ∧ inner b v = 0 := by
  by_cases eq : crossR a b = 0
  · obtain ⟨v,hv,ev⟩ := perpendicular_one a
    have h := lagrange a b v
    rw [eq,ha,ev,zero_mul,sub_zero,one_mul] at h
    exact ⟨v,hv,ev,by rw [← h]; simp [inner]⟩
  obtain ⟨s,_,h⟩ := scale_unit eq
  exact ⟨_,h,perpendicular a b s⟩

theorem frame (a b : R) : ∃ u v : R,
    len u = 1 ∧ len v = 1 ∧ inner a u = 0 ∧ inner b v = 0 ∧ triple u v (crossR u v) ≠ 0 := by
  obtain ⟨u,hu,ua⟩ := perpendicular_one a
  obtain ⟨v,hv,uv,vb⟩ := perpendicular_two u b hu
  have t (w : R) : triple u v w = inner (crossR u v) w := by
    simp only [triple,crossR,inner]
    ring
  refine ⟨u,v,hu,hv,ua,vb,?_⟩
  rw [t,lagrange,hu,uv,show inner v v = 1 from hv]
  norm_num

theorem unconstrained (p : R) :
    ∃ x : ℕ → V, Tendsto (fun i => lift (x i)) atTop (𝓝 p) := by
  obtain ⟨x,_,_,hx⟩ := Real.exists_seq_rat_strictMono_tendsto p.1
  obtain ⟨y,_,_,hy⟩ := Real.exists_seq_rat_strictMono_tendsto p.2.1
  obtain ⟨z,_,_,hz⟩ := Real.exists_seq_rat_strictMono_tendsto p.2.2
  exact ⟨fun i => (x i,y i,z i),hx.prodMk_nhds (hy.prodMk_nhds hz)⟩

theorem unit_sequence {u : R} (hu : len u = 1) :
    ∃ n : ℕ → V, (∀ i, dot (n i) (n i) = 1) ∧
      Tendsto (fun i => lift (n i)) atTop (𝓝 u) := by
  obtain ⟨x,_,hx⟩ := approximants hu
  refine ⟨fun i => free (x i),fun _ => free_unit _,?_⟩
  have e := err_tendsto hx
  apply of_error_le (e:=fun i => 22 * err (lift (x i)) u)
  · simpa only [mul_zero] using e.const_mul 22
  filter_upwards [e.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i h
  exact (free_error (x:=x i) hu le_rfl (le_of_lt h)).2

theorem anchor {a n : ℕ → V} {A X u : R}
    (ha : Tendsto (fun i => lift (a i)) atTop (𝓝 A))
    (hn : Tendsto (fun i => lift (n i)) atTop (𝓝 u))
    (h : inner (A-X) u = 0) :
    Tendsto (fun i => (dot (a i) (n i) : ℝ)) atTop (𝓝 (inner X u)) := by
  have sub : inner (A-X) u = inner A u - inner X u := by simp [inner]; ring
  rw [sub,sub_eq_zero] at h
  simpa only [lift_dot,h] using inner_limit ha hn

def meeting (a d n m : V) (h : ℚ) : Triple :=
  ⟨(n,dot a n),(m,dot d m),(cross n m,h)⟩

theorem bridge {a d : ℕ → V} {A D : R}
    (ha : Tendsto (fun i => lift (a i)) atTop (𝓝 A))
    (hd : Tendsto (fun i => lift (d i)) atTop (𝓝 D)) (X : R) :
    ∃ x n m : ℕ → V, Tendsto (fun i => lift (x i)) atTop (𝓝 X) ∧
      ∀ᶠ i in atTop, Seed (a i) (x i) (n i) ∧ Seed (x i) (d i) (m i) := by
  obtain ⟨u,v,hu,hv,ua,vd,det⟩ := frame (A-X) (D-X)
  obtain ⟨n,un,hn⟩ := unit_sequence hu
  obtain ⟨m,um,hm⟩ := unit_sequence hv
  obtain ⟨h,_,_,hh⟩ := Real.exists_seq_rat_strictMono_tendsto (inner X (crossR u v))
  have hc : Tendsto (fun i => lift (cross (n i) (m i))) atTop (𝓝 (crossR u v)) := by
    simpa only [lift_crossR] using cross_limit hn hm
  let t := fun i => meeting (a i) (d i) (n i) (m i) (h i)
  obtain ⟨good,lim⟩ := meet_limit (t:=t) hn hm hc (anchor ha hn ua) (anchor hd hm vd) hh det
  refine ⟨fun i => (t i).point,n,m,lim,?_⟩
  filter_upwards [good] with i e
  have z := Triple.hits e
  exact ⟨⟨un i,z.1.symm⟩,⟨um i,z.2.1⟩⟩

end Initial

theorem start (A B C D : R) :
    ∃ s : ℕ → Boundary,
      Tendsto (fun i => lift (s i).a) atTop (𝓝 A) ∧
      Tendsto (fun i => lift (s i).b) atTop (𝓝 B) ∧
      Tendsto (fun i => lift (s i).c) atTop (𝓝 C) ∧
      Tendsto (fun i => lift (s i).d) atTop (𝓝 D) ∧
      (∀ᶠ i in atTop, (s i).Valid) := by
  obtain ⟨a,ha⟩ := Initial.unconstrained A
  obtain ⟨d,hd⟩ := Initial.unconstrained D
  obtain ⟨b,ab,bd,hb,eb⟩ := Initial.bridge ha hd B
  obtain ⟨c,ac,cd,hc,ec⟩ := Initial.bridge ha hd C
  refine ⟨fun i => ⟨a i,b i,c i,d i,ab i,ac i,bd i,cd i⟩,ha,hb,hc,hd,?_⟩
  exact (eb.and ec).mono fun _ h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩

#print axioms start
end SaddleMount.TrianglePair.Approx
end
