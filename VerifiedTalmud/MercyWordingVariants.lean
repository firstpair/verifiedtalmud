import VerifiedTalmud.Catalog

namespace Talmud.MercyWordingVariants
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:3:2.
MODELING: Test the two variant prepositions as support for the complaint or the limit reading. Treat the first report's bracketed Phineas as the supplied reading, not independent manuscript evidence. -/

def complaint (p : Person) (over : Prop) := p=«rabbi-pinchas» ∧ over

def limit (untilWord : Prop) := untilWord

theorem distinctSupport (over : Prop) (untilWord : Prop) : ((complaint «rabbi-pinchas» over ∨ limit untilWord) ∧ ¬(complaint «rabbi-pinchas» over ∧ limit untilWord)) ↔ (over ↔ ¬untilWord) := by
  unfold complaint limit at *
  grind

theorem competingEvidence (over : Prop) (untilWord : Prop) : complaint «rabbi-pinchas» over → ((complaint «rabbi-pinchas» over ∧ limit untilWord) ↔ untilWord) := by
  unfold complaint limit at *
  grind

end Talmud.MercyWordingVariants
