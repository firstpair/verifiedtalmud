import VerifiedTalmud.Catalog

namespace Talmud.ParallelWarnings
open Catalog

/- SOURCE: Bava Batra 79a:2–3.
MODELING: Compare Rav's fire image with the second warning transmitted by Rav Dimi. Use conditional readings, without equating the images or inferring the converse of either warning. -/

def first (p : Person) (departed : Prop) (fire : Prop) := p=rav ∧ (departed → fire)

def second (p : Person) (departed : Prop) (gehenna : Prop) := p=«rav-dimi» ∧ (departed → gehenna)

theorem whenTheTwoWarningsDiverge (departed : Prop) (fire : Prop) (gehenna : Prop) : ¬(first rav departed fire ↔ second «rav-dimi» departed gehenna) ↔ departed ∧ ¬(fire ↔ gehenna) := by
  unfold first second at *
  grind

theorem noReverseInference (fire : Prop) (gehenna : Prop) : fire → gehenna → first rav True fire ∧ second «rav-dimi» True gehenna ∧ first rav False fire ∧ second «rav-dimi» False gehenna := by
  unfold first second at *
  grind

end Talmud.ParallelWarnings
