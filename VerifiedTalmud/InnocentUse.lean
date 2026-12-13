import VerifiedTalmud.Catalog

namespace Talmud.InnocentUse
open Catalog

/- SOURCE: Avodah Zarah 15b:4–5.
MODELING: Ashi replaces a duty-based inference with the possibility of innocent use. Compare the two classifiers as tests of the proposed permission, not an exhaustive rule. -/

def disagrees (p : Person) (duty : Prop) (innocent : Prop) := p=«rav-ashi» ∧ (¬(innocent ↔ ¬duty))

theorem criterion (duty : Prop) (innocent : Prop) : disagrees «rav-ashi» duty innocent ↔ (duty ∧ innocent) ∨ (¬duty ∧ ¬innocent) := by
  unfold disagrees at *
  grind

theorem consequence (duty : Prop) (innocent : Prop) : disagrees «rav-ashi» duty innocent ↔ ¬disagrees «rav-ashi» duty (¬innocent) := by
  unfold disagrees at *
  grind

end Talmud.InnocentUse
