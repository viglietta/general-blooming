import LockAlign
import StripMarks
import LockProjection

noncomputable section
namespace SmallLock
open SaddleShell

structure LockInit (O R S U B L V C K : Point) : Prop where
  good : Base.Good R S O
  hR : R.2.2 = -1
  hS : S.2.2 = -1
  hl : StripInit O R U B L
  hr : StripInit O S V C K
  gap : (199/100:ℝ)^2 < stripH R S
  initial : (rawChart R S (stripX U B) (stripX V C)
    (stripA U B L) (stripA V C K)).Ordered

structure TrackSide (O M U B L o m u b l : Point) : Prop where
  mu : sqDist m u = sqDist M U
  ou : sqDist o u = sqDist O U
  bu : sqDist b u = sqDist B U
  ob : sqDist o b = sqDist O B
  ul : sqDist u l = sqDist U L
  bl : sqDist b l = sqDist B L

structure Tracks (O R S U B L V C K : Point) (o r s u b l v c k : ℝ → Point) : Prop where
  co : Continuous o
  cr : Continuous r
  cs : Continuous s
  cu : Continuous u
  cb : Continuous b
  cl : Continuous l
  cv : Continuous v
  cc : Continuous c
  ck : Continuous k
  so : o 0 = O
  sr : r 0 = R
  ss : s 0 = S
  su : u 0 = U
  sb : b 0 = B
  sl : l 0 = L
  sv : v 0 = V
  sc : c 0 = C
  sk : k 0 = K
  qp : ∀ t ∈ Set.Icc (0:ℝ) 4, sqDist (s t) (r t) = sqDist S R
  op : ∀ t ∈ Set.Icc (0:ℝ) 4, sqDist (o t) (r t) = sqDist O R
  qo : ∀ t ∈ Set.Icc (0:ℝ) 4, sqDist (s t) (o t) = sqDist S O
  left : ∀ t ∈ Set.Icc (0:ℝ) 4, TrackSide O R U B L (o t) (r t) (u t) (b t) (l t)
  right : ∀ t ∈ Set.Icc (0:ℝ) 4, TrackSide O S V C K (o t) (s t) (v t) (c t) (k t)
  avoidL : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i ∈ Set.Ioo (0:ℝ) 1, ∀ j ∈ Set.Ioo (0:ℝ) 1,
    ∀ m ∈ Set.Ioo (0:ℝ) 1, mix3 (mix3 (u t) (b t) i) (l t) j ≠ mix3 (r t) (s t) m
  avoidR : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i ∈ Set.Ioo (0:ℝ) 1, ∀ j ∈ Set.Ioo (0:ℝ) 1,
    ∀ m ∈ Set.Ioo (0:ℝ) 1, mix3 (mix3 (v t) (c t) i) (k t) j ≠ mix3 (r t) (s t) m
  avoidLR : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i ∈ Set.Ioo (0:ℝ) 1, ∀ j ∈ Set.Ioo (0:ℝ) 1,
    ∀ m ∈ Set.Ioo (0:ℝ) 1, ∀ n ∈ Set.Ioo (0:ℝ) 1,
      mix3 (mix3 (u t) (b t) i) (l t) j ≠ mix3 (mix3 (v t) (c t) m) (k t) n
  terminal : PlanarFace {r 4,s 4,u 4,b 4,v 4,c 4}

end SmallLock
