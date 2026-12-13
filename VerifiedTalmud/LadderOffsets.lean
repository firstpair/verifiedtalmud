import VerifiedTalmud.Catalog

namespace Talmud.LadderOffsets
open Catalog

/- SOURCE: Eruvin 77b:6–7.
MODELING: Hold the ten-handbreadth wall height and both four-handbreadth ladders fixed. Measure wall width and offset in handbreadths. -/

def linked (p : Person) (width offset : Nat) :=
  p=abaye ∧ (4≤width ∨ offset<3)

theorem allOffsets (w : Nat) : (∀ d, linked abaye w d) ↔ 4≤w := by
  constructor
  · intro h; specialize h 3; unfold linked at h; grind
  · unfold linked; grind

theorem corner (w d : Nat) : (¬linked abaye w d ∧ linked abaye (w+1) d ∧ linked abaye w (d-1)) ↔ w=3 ∧ d=3 := by
  unfold linked at *
  grind

end Talmud.LadderOffsets
