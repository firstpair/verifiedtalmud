import VerifiedTalmud.Catalog

namespace Talmud.FlavorObjection
open Catalog

/- SOURCE: Chullin 99a:5–9.
MODELING: Model Abaye’s quotation about unlike kinds as a taste criterion. Treat the numerical test as a separate Boolean premise to avoid deciding the denominator or the later suggested sixtyfold measure. -/

def quotePermits (p : Person) (taste : Prop) := p=abaye ∧ ¬taste

theorem difference (ratio taste : Prop) : ¬(ratio ↔ quotePermits abaye taste) ↔ (ratio ∧ taste) ∨ (¬ratio ∧ ¬taste) := by
  unfold quotePermits at *
  grind

theorem independent (r : Prop) : ¬(∀ t, r ↔ quotePermits abaye t) := by
  unfold quotePermits
  intro h; have a := h True; have b := h False; grind

end Talmud.FlavorObjection
