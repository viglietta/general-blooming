import Boxes

namespace FreeNet
noncomputable section
variable {E V : Type}
open SaddleMount

theorem box_top {x y : ℝ} : miss (some (top,full)) x y ↔ (x = 4 → 4 < |y|) := by
  simp [miss,full,top,Band.Contains]; grind

theorem box_bot {x y : ℝ} : miss (some (bot,full)) x y ↔ (x = -4 → 4 < |y|) := by
  simp [miss,full,bot,Band.Contains]; grind

theorem box_rtop {x y : ℝ} : miss (some (full,top)) x y ↔ (y = 4 → 4 < |x|) := by
  simp [miss,full,top,Band.Contains]; grind

theorem box_rbot {x y : ℝ} : miss (some (full,bot)) x y ↔ (y = -4 → 4 < |x|) := by
  simp [miss,full,bot,Band.Contains]; grind

theorem box_go {x y : ℝ} : miss (some (low,top)) x y ↔
    (y = 4 → |x| ≤ 4 → 1 < x) := by
  simp [miss,low,top,Band.Contains,abs_le]; grind

theorem empty_miss {x y : ℝ} : miss none x y := by simp [miss]

namespace Network
variable (G : Network E V)

def misses (j₀ : V) (r : State E V) :=
  ∀ l k, miss (G.rect j₀ l k) (readL r l) (readR r k)

theorem read_table (j₀ : V) (r : State E V) (hs : ∀ j, (G.gate j).simple) :
    G.misses j₀ r ↔ G.avoids j₀ r := by
  classical
  constructor
  · intro m
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, box_rbot.mp (m .u .g), ?_⟩,
      fun j => (G.ordinary j₀ r j (hs j)).mp (fun i => m (.x i) (.b j))⟩
    · exact fun i => ⟨box_top.mp (m (.x i) .p), box_bot.mp (m (.x i) .q)⟩
    · rintro k (rfl|rfl|rfl)
      · exact ⟨box_top.mp (m .u .p), box_bot.mp (m .u .q)⟩
      · exact ⟨box_top.mp (m .v .p), box_bot.mp (m .v .q)⟩
      · exact ⟨box_top.mp (m .w .p), box_bot.mp (m .w .q)⟩
    · rintro k (rfl|rfl)
      · exact ⟨box_top.mp (m .s .g), box_bot.mp (by simpa [rect,readL,readR] using m .s (.b j₀))⟩
      · exact ⟨box_top.mp (m .t .g), box_bot.mp (by simpa [rect,readL,readR] using m .t (.b j₀))⟩
    · rintro k (rfl|rfl)
      · exact ⟨box_rtop.mp (m .s .p), box_rbot.mp (m .t .p)⟩
      · exact ⟨box_rtop.mp (m .s .q), box_rbot.mp (m .t .q)⟩
    · exact fun j => ⟨box_rtop.mp (m .v (.b j)), box_rbot.mp (m .w (.b j))⟩
    · exact fun h i => box_go.mp (m (.x i) .g) h

  · rintro ⟨⟨x,u,s,p,b,g,go⟩,ok⟩ l k
    rcases l with i | _ | _ | _ | _ | _ <;> rcases k with j | _ | _ | _
    · exact (G.ordinary j₀ r j (hs j)).mpr (ok j) i
    · exact box_go.mpr (fun h => go h i)
    · exact box_top.mpr (x i).1
    · exact box_bot.mpr (x i).2
    · simp only [rect]
      split
      · subst j; exact box_bot.mpr (s _ (.inl rfl)).2
      · exact empty_miss
    · exact box_top.mpr (s _ (.inl rfl)).1
    · exact box_rtop.mpr (p _ (.inl rfl)).1
    · exact box_rtop.mpr (p _ (.inr rfl)).1
    · simp only [rect]
      split
      · subst j; exact box_bot.mpr (s _ (.inr rfl)).2
      · exact empty_miss
    · exact box_top.mpr (s _ (.inr rfl)).1
    · exact box_rbot.mpr (p _ (.inl rfl)).2
    · exact box_rbot.mpr (p _ (.inr rfl)).2
    · exact empty_miss
    · exact box_rbot.mpr g
    · exact box_top.mpr (u _ (.inl rfl)).1
    · exact box_bot.mpr (u _ (.inl rfl)).2
    · exact box_rtop.mpr (b j).1
    · exact empty_miss
    · exact box_top.mpr (u _ (.inr (.inl rfl))).1
    · exact box_bot.mpr (u _ (.inr (.inl rfl))).2
    · exact box_rbot.mpr (b j).2
    · exact empty_miss
    · exact box_top.mpr (u _ (.inr (.inr rfl))).1
    · exact box_bot.mpr (u _ (.inr (.inr rfl))).2

end Network
end
end FreeNet
