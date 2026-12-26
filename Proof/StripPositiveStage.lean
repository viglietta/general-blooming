import StripPositiveData

noncomputable section
namespace PairedInteger.Strip.Topology.Uniform
open FreeNet.Distributed FreeNet.Distributed.Twelve SaddleKin
open ShellScale ShellScale.Local
open SaddleShell (Point)
open DividerTree (Support)
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 410000

variable {b n : ℕ} {I : SingleCut.Instance n} {Z : Scheme I} {r D : ℝ} {S : Scale I r D}
    {dial : Blade I → ℝ} {x y : SaddlePolygon.Point} {q : ℝ} {w : Window}

def any_baseSet (Z : Scheme I) (S : Scale I r D)
    (p : Support (groups I)) : Set Point :=
  Z.spatial S 0 (.inl p) '' Z.support S p

theorem any_support_chart (s : Data b Z S) {p : Support (groups I)}
    (hx : x ∈ Z.support S p) :
    Chart (capacity b) (any_baseSet Z S p) (Z.spatial S 0 (.inl p) x) := by
  have a := still (s.vertices (.inl p)) (x:=x) (by rw [Z.region_eq]; exact hx)
  rw [Z.world_eq] at a
  apply push a
  rintro _ ⟨y,hy,rfl⟩
  rw [Z.region_eq] at hy
  exact ⟨y,hy,(Z.world_eq S 0 (.inl p) y).symm⟩

theorem any_row_chart (s : Data b Z S) {i : Row I}
    (v : Window.Admits .left ((Z.board S).row i) q w)
    (hx : x ∈ Front.blade Z S (.inl i)) :
    Chart (capacity b) (track .left ((Z.board S).row i) w (Front.blade Z S (.inl i)))
      (coords (Front.move .left ((Z.board S).row i) q x)) := by
  have e (y) : (Z.sheet S 0 (.inr (.inl i))).world y =
      coords (Front.move .left ((Z.board S).row i) 0 y) := by
    simp only [Z.world_eq,Scheme.spatial,Front.put,Sum.elim_inr,Sum.elim_inl,Pi.zero_apply]
  exact track_chart (s.vertices (.inr (.inl i))) (Z.region_eq S 0 _) e (Front.soundL Z S i)
    (s.row i) v hx

theorem any_col_chart (s : Data b Z S) {i : Col I}
    (v : Window.Admits .right ((Z.board S).col i) q w)
    (hx : x ∈ Front.blade Z S (.inr i)) :
    Chart (capacity b) (track .right ((Z.board S).col i) w (Front.blade Z S (.inr i)))
      (coords (Front.move .right ((Z.board S).col i) q x)) := by
  have e (y) : (Z.sheet S 0 (.inr (.inr i))).world y =
      coords (Front.move .right ((Z.board S).col i) 0 y) := by
    simp only [Z.world_eq,Scheme.spatial,Front.put,Sum.elim_inr,Pi.zero_apply]
  exact track_chart (s.vertices (.inr (.inr i))) (Z.region_eq S 0 _) e (Front.soundR Z S i)
    (s.col i) v hx

theorem any_left_whole (stage : Front.Stage Z S dial) (i : Row I) :
    Window.Admits .left ((Z.board S).row i) (dial (.inl i)) .whole :=
  (Window.whole_iff (Front.soundL Z S i)).mpr
    ⟨Front.stage_lo Z S stage _,(Front.allowedL Z S stage i).2⟩

theorem any_right_whole (stage : Front.Stage Z S dial) (i : Col I) :
    Window.Admits .right ((Z.board S).col i) (dial (.inr i)) .whole :=
  (Window.whole_iff (Front.soundR Z S i)).mpr
    ⟨Front.stage_lo Z S stage _,(Front.allowedR Z S stage i).2⟩

def any_bladePoint (Z : Scheme I) (S : Scale I r D)
    (dial : Blade I → ℝ) (i : Blade I) (x : SaddlePolygon.Point) :=
  coords (Front.put Z S dial i x)

theorem any_left_order (stage : Front.Stage Z S dial)
    {i j : Row I} (h : Z.rowNum j < Z.rowNum i)
    : 2*|dial (.inl j)| ≤ r^10 ∨ dial (.inl i) = Front.finish Z S (.inl i) := by
  rcases stage with ⟨p,e,rfl⟩|rel
  · exact .inl (Front.small_dial S.left.toSmall e _)
  rcases rel.left i j h with eq|eq
  · exact .inl (by rw [eq]; exact Front.small_five S.left.toSmall)
  exact .inr eq

theorem any_right_order (stage : Front.Stage Z S dial)
    {i j : Col I} (h : Z.colNum j < Z.colNum i)
    : 2*|dial (.inr j)| ≤ r^10 ∨ dial (.inr i) = Front.finish Z S (.inr i) := by
  rcases stage with ⟨p,e,rfl⟩|rel
  · exact .inl (Front.small_dial S.left.toSmall e _)
  rcases rel.right i j h with eq|eq
  · exact .inl (by rw [eq]; exact Front.small_five S.left.toSmall)
  exact .inr eq

theorem any_row_gauge (s : Data b Z S) (dial : Blade I → ℝ) (i : Row I)
    (hx : x ∈ Front.blade Z S (.inl i)) :
    Gauge (capacity b) .left ((Z.board S).row i) (Front.blade Z S (.inl i))
      (dial (.inl i)) (any_bladePoint Z S dial (.inl i) x) := by
  intro w hw
  simp only [any_bladePoint,Front.put,Sum.elim_inl]
  exact any_row_chart (i:=i) s hw hx

theorem any_col_gauge (s : Data b Z S) (dial : Blade I → ℝ) (i : Col I)
    (hx : x ∈ Front.blade Z S (.inr i)) :
    Gauge (capacity b) .right ((Z.board S).col i) (Front.blade Z S (.inr i))
      (dial (.inr i)) (any_bladePoint Z S dial (.inr i) x) := by
  intro w hw
  simp only [any_bladePoint,Front.put,Sum.elim_inr]
  exact any_col_chart (i:=i) s hw hx

theorem any_left_gap (s : Data b Z S) (stage : Front.Stage Z S dial)
    {i j : Row I} (h : Z.rowNum j < Z.rowNum i)
    (hx : x ∈ Front.blade Z S (.inl i)) (hy : y ∈ Front.blade Z S (.inl j)) :
    Reserved (capacity b) (any_bladePoint Z S dial (.inl i) x) (any_bladePoint Z S dial (.inl j) y) :=
  left_rails (T:=S) (i:=i) (j:=j) h (any_row_gauge s dial i hx) (any_row_gauge s dial j hy)
    (any_left_whole stage i) (any_left_whole stage j) (any_left_order stage h)

theorem any_right_gap (s : Data b Z S) (stage : Front.Stage Z S dial)
    {i j : Col I} (h : Z.colNum j < Z.colNum i)
    (hx : x ∈ Front.blade Z S (.inr i)) (hy : y ∈ Front.blade Z S (.inr j)) :
    Reserved (capacity b) (any_bladePoint Z S dial (.inr i) x) (any_bladePoint Z S dial (.inr j) y) :=
  right_rails (T:=S) (i:=i) (j:=j) h (any_col_gauge s dial i hx) (any_col_gauge s dial j hy)
    (any_right_whole stage i) (any_right_whole stage j) (any_right_order stage h)

theorem any_cross_gap (s : Data b Z S) (stage : Front.Stage Z S dial)
    {i : Row I} {j : Col I}
    (hx : x ∈ Front.blade Z S (.inl i)) (hy : y ∈ Front.blade Z S (.inr j)) :
    Apart b (any_bladePoint Z S dial (.inl i) x) (any_bladePoint Z S dial (.inr j) y) := by
  rcases other_gap stage hx hy with a|⟨rel,e⟩
  · apply far_gap
    rintro ⟨e,f,g⟩
    have t := pow_le_pow_left₀ (show 0 ≤ front b by exact (tiny_pos _).le) s.small 47
    exact a ⟨e.trans t,f.trans t,g.trans t⟩
  exact from_reserve (last_gap (i:=i) (j:=j) rel e (any_row_gauge s dial i hx) (any_col_gauge s dial j hy))

theorem any_blades_gap (s : Data b Z S) (stage : Front.Stage Z S dial)
    {i j : Blade I} (ne : i ≠ j) (hx : x ∈ Front.blade Z S i) (hy : y ∈ Front.blade Z S j) :
    Apart b (any_bladePoint Z S dial i x) (any_bladePoint Z S dial j y) := by
  rcases i with i|i <;> rcases j with j|j
  · rcases lt_or_gt_of_ne (Z.row_inj.ne (show i ≠ j by simpa using ne)) with h|h
    · exact (from_reserve (any_left_gap s stage (place_lt h) hy hx)).symm
    exact from_reserve (any_left_gap s stage (place_lt h) hx hy)
  · exact any_cross_gap s stage hx hy
  · exact (any_cross_gap s stage hy hx).symm
  rcases lt_or_gt_of_ne (Z.col_inj.ne (show i ≠ j by simpa using ne)) with h|h
  · exact (from_reserve (any_right_gap s stage (place_lt h) hy hx)).symm
  exact from_reserve (any_right_gap s stage (place_lt h) hx hy)

theorem any_support_fixed (q : Blade I → ℝ) (s : Support (groups I)) (x : SaddlePolygon.Point) :
    Z.spatial S q (.inl s) x = Z.spatial S 0 (.inl s) x := by
  simp only [Scheme.spatial,Sum.elim_inl]

variable {i j : Support (groups I)}

theorem any_supports_gap (s : Data b Z S) (stage : Front.Stage Z S dial)
    (ne : Sum.inl i ≠ (Sum.inl j : Tile I))
    (u : ¬ Z.link (.inl i) (.inl j)) (v : ¬ Z.link (.inl j) (.inl i))
    (hx : x ∈ Z.support S i) (hy : y ∈ Z.support S j) :
    Apart b (Z.spatial S 0 (.inl i) x) (Z.spatial S 0 (.inl j) y) := by
  apply chart_gap (any_support_chart (p:=i) s hx) (any_support_chart (p:=j) s hy)
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ e
  have d := (any_support_fixed (Z:=Z) (S:=S) dial i a).trans
    (e.trans (any_support_fixed (Z:=Z) (S:=S) dial j b).symm)
  exact (Z.connected S stage ne (x:=a) (y:=b) ha hb d).elim u v

theorem any_mixed_gap (s : Data b Z S) (stage : Front.Stage Z S dial)
    {j : Blade I} (u : ¬ Z.link (.inl i) (.inr j))
    (hx : x ∈ Z.support S i) (hy : y ∈ Front.blade Z S j) :
    Apart b (Z.spatial S 0 (.inl i) x) (any_bladePoint Z S dial j y) := by
  rcases j with l|k
  · apply chart_gap (any_support_chart (p:=i) s hx) (any_row_gauge s dial l hy .whole (any_left_whole stage l))
    rintro _ ⟨a,ha,rfl⟩ _ ⟨q,hq,b,hb,rfl⟩ e
    simp only [Scheme.spatial,Sum.elim_inl] at e
    have h := Window.allows (Front.soundL Z S l) hq
    exact u (Z.row_contact S l (p:=i) (z:=a) (x:=b) ha hb h (congrArg point e.symm)).1
  · apply chart_gap (any_support_chart (p:=i) s hx) (any_col_gauge s dial k hy .whole (any_right_whole stage k))
    rintro _ ⟨a,ha,rfl⟩ _ ⟨q,hq,b,hb,rfl⟩ e
    simp only [Scheme.spatial,Sum.elim_inl] at e
    have h := Window.allows (Front.soundR Z S k) hq
    exact u (Z.col_contact S k (p:=i) (z:=a) (x:=b) ha hb h (congrArg point e.symm)).1

theorem stage_gap (s : Data b Z S) (stage : Front.Stage Z S dial)
    {i j : Tile I} (ne : i ≠ j) (u : ¬ Z.link i j) (v : ¬ Z.link j i)
    (hx : x ∈ Z.zone S i) (hy : y ∈ Z.zone S j) :
    Apart b (Z.spatial S dial i x) (Z.spatial S dial j y) := by
  rcases i with i|i <;> rcases j with j|j
  · rw [any_support_fixed dial i x,any_support_fixed dial j y]
    exact any_supports_gap s stage ne u v hx hy
  · rw [any_support_fixed dial i x]
    exact any_mixed_gap s stage u hx hy
  · rw [any_support_fixed dial j y]
    exact (any_mixed_gap s stage v hy hx).symm
  exact any_blades_gap s stage (show i ≠ j by simpa using ne) hx hy

#print axioms stage_gap
end PairedInteger.Strip.Topology.Uniform
end
