import VerifiedTalmud.Catalog

namespace Talmud.IrregularVineyard
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 5:1:1.
MODELING: Compare the two-against-three pattern with Meir's appearance ground in an irregular planting. Test under the explicit hypothesis that the pattern suffices for the appearance. -/

def standard (pattern : Prop) := pattern

def visible (p : Person) (appearance : Prop) := p=«rabbi-meir» ∧ appearance

theorem noLoss (pattern : Prop) (appearance : Prop) : (pattern → appearance) → standard pattern → visible «rabbi-meir» appearance := by
  unfold standard visible at *
  grind

theorem exactGain (pattern : Prop) (appearance : Prop) : (pattern → appearance) → (¬(standard pattern ↔ visible «rabbi-meir» appearance) ↔ appearance ∧ ¬pattern) := by
  unfold standard visible at *
  grind

end Talmud.IrregularVineyard
