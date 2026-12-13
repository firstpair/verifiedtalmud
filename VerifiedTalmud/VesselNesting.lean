import VerifiedTalmud.Catalog

namespace Talmud.VesselNesting
open Catalog

/- SOURCE: Yoma 58a:4–6.
MODELING: Ḥisda reads the full bowl in the empty one as nesting. A second pouring for mixing defeats the argument from redundancy. Test whether the passage itself decides interposition. -/

def vesselNesting (p : Person) (nested : Prop) (secondPour : Prop) (valid : Prop) := p=«rav-chisda» ∧ ((nested ∨ secondPour) ∧ (nested → valid))

theorem criterion (nested : Prop) (valid : Prop) : vesselNesting «rav-chisda» nested False valid ↔ nested ∧ valid := by
  unfold vesselNesting at *
  grind

theorem consequence : vesselNesting «rav-chisda» False True True ∧ vesselNesting «rav-chisda» False True False := by
  unfold vesselNesting at *
  grind

end Talmud.VesselNesting
