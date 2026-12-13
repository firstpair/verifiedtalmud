import VerifiedTalmud.Catalog

namespace Talmud.TerraceReading
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 6:2:3.
MODELING: Use the text’s objection that two rows on the terrace defeat a row-based reading. Treat the proposed meanings as exclusive. -/

def options (rowHigher : Prop) (terraceHigher : Prop) := ¬(rowHigher ↔ terraceHigher)

def test (twoRows : Prop) (rowHigher : Prop) := twoRows → ¬rowHigher

theorem forcedTerrace (twoRows : Prop) (rowHigher : Prop) (terraceHigher : Prop) : twoRows → (options rowHigher terraceHigher ∧ test twoRows rowHigher ↔ terraceHigher ∧ ¬rowHigher) := by
  unfold options test at *
  grind

theorem evidenceGap (twoRows : Prop) : ¬twoRows → options True False ∧ test twoRows True ∧ options False True ∧ test twoRows False := by
  unfold options test at *
  grind

end Talmud.TerraceReading
