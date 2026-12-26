import SmallStripPath
import StripMovingDefs

noncomputable section
namespace SmallLock
open SaddleShell

private theorem TrackSide.transport {O M U B L o m u b l : Point}
    (h : TrackSide O M U B L o m u b l) {f : Point → Point}
    (iso : ∀ x y, sqDist (f x) (f y) = sqDist x y) (ho : f o = O) (hm : f m = M) :
    StripRigid O M U B L (f u) (f b) (f l) := by
  refine ⟨?_, ?_, (iso b u).trans h.bu, ?_, (iso u l).trans h.ul, (iso b l).trans h.bl⟩
  · simpa only [hm] using (iso m u).trans h.mu
  · simpa only [ho] using (iso o u).trans h.ou
  · simpa only [ho] using (iso o b).trans h.ob

private theorem normalize_avoid {R S r s u b l : Point} {i j m : ℝ}
    (h : mix3 (mix3 u b i) l j ≠ mix3 r s m) {f : Point → Point}
    (iso : ∀ x y, sqDist (f x) (f y) = sqDist x y) (inj : Function.Injective f)
    (hr : f r = R) (hs : f s = S) :
    mix3 (mix3 (f u) (f b) i) (f l) j ≠ mix3 R S m := by
  simpa only [Base.mixes iso, hr, hs] using inj.ne h

private theorem normalize_apart {u b l v c k : Point} {i j m n : ℝ}
    (h : mix3 (mix3 u b i) l j ≠ mix3 (mix3 v c m) k n) {f : Point → Point}
    (iso : ∀ x y, sqDist (f x) (f y) = sqDist x y) (inj : Function.Injective f) :
    mix3 (mix3 (f u) (f b) i) (f l) j ≠ mix3 (mix3 (f v) (f c) m) (f k) n := by
  simpa only [Base.mixes iso] using inj.ne h

variable {O R S U B L V C K : Point} {o r s u b l v c k : ℝ → Point}

theorem tracks_lock (h : LockInit O R S U B L V C K)
    (paths : Tracks O R S U B L V C K o r s u b l v c k) : False := by
  obtain ⟨d,g⟩ := Base.exists_base h.good
  have fits (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) : d.Fits (r t) (s t) (o t) :=
    ⟨(paths.qp t ht).trans g.pq, (paths.op t ht).trans g.po, (paths.qo t ht).trans g.qo⟩
  let aligned := fun (x : ℝ → Point) (t : ℝ) => g.align (r t) (s t) (o t) (x t)
  have start (x : ℝ → Point) : aligned x 0 = x 0 := by
    simp only [aligned,paths.sr,paths.ss,paths.so,g.align0]
  have cont {x : ℝ → Point} (hx : Continuous x) : ContinuousOn (aligned x) (Set.Icc (0:ℝ) 4) :=
    (g.continuous paths.cr paths.cs paths.co hx).continuousOn
  have left : SideMotion O R U B L (aligned u) (aligned b) (aligned l) := by
    refine ⟨cont paths.cu, cont paths.cb, cont paths.cl,
      (start u).trans paths.su, (start b).trans paths.sb, (start l).trans paths.sl, ?_⟩
    intro t ht
    obtain ⟨hr,_,ho⟩ := g.normalizes (fits t ht)
    exact (paths.left t ht).transport (g.isometry (fits t ht)) ho hr
  have right : SideMotion O S V C K (aligned v) (aligned c) (aligned k) := by
    refine ⟨cont paths.cv, cont paths.cc, cont paths.ck,
      (start v).trans paths.sv, (start c).trans paths.sc, (start k).trans paths.sk, ?_⟩
    intro t ht
    obtain ⟨_,hs,ho⟩ := g.normalizes (fits t ht)
    exact (paths.right t ht).transport (g.isometry (fits t ht)) ho hs
  refine strip_lock h.hR h.hS h.hl h.hr h.gap h.initial left right ?_ ?_ ?_ ?_
  · intro t ht i hi j hj m hm
    obtain ⟨hr,hs,_⟩ := g.normalizes (fits t ht)
    exact normalize_avoid (paths.avoidL t ht i hi j hj m hm)
      (g.isometry (fits t ht)) (g.inj (fits t ht)) hr hs
  · intro t ht i hi j hj m hm
    obtain ⟨hr,hs,_⟩ := g.normalizes (fits t ht)
    exact normalize_avoid (paths.avoidR t ht i hi j hj m hm)
      (g.isometry (fits t ht)) (g.inj (fits t ht)) hr hs
  · intro t ht i hi j hj m hm n hn
    exact normalize_apart (paths.avoidLR t ht i hi j hj m hm n hn)
      (g.isometry (fits t ht)) (g.inj (fits t ht))
  · have finish := fits 4 (by norm_num)
    obtain ⟨hr,hs,_⟩ := g.normalizes finish
    obtain ⟨X,Y,hne,hplane⟩ := paths.terminal
    let f := g.align (r 4) (s 4) (o 4)
    have plane : PlanarFace (f '' {r 4,s 4,u 4,b 4,v 4,c 4}) := by
      refine ⟨f X,f Y,(g.inj finish).ne hne,?_⟩
      rintro _ ⟨p,hp,rfl⟩
      unfold f
      rw [g.isometry finish,g.isometry finish]
      exact hplane p hp
    simpa only [Set.image_insert_eq,Set.image_singleton,f,hr,hs,aligned] using plane

end SmallLock
