import VerifiedTalmud.Catalog

namespace Talmud.DoubtfulMisuse
open Catalog

/- SOURCE: Zevachim 48a:7–10.
MODELING: Pappa attributes the Rabbis' exclusion to their specific analogy rather than a general inability to derive rules. Test the joint karet and sin-offering profile. -/

def doubtfulMisuse (p : Person) (deliberate : Prop) (inadvertent : Prop) (derive : Prop) := p=«rav-pappa» ∧ (derive ∧ deliberate ∧ inadvertent)

theorem criterion (deliberate : Prop) (inadvertent : Prop) : doubtfulMisuse «rav-pappa» deliberate inadvertent True ∧ ¬doubtfulMisuse «rav-pappa» deliberate inadvertent False ↔ deliberate ∧ inadvertent := by
  unfold doubtfulMisuse at *
  grind

theorem consequence (deliberate : Prop) (inadvertent : Prop) : ¬doubtfulMisuse «rav-pappa» deliberate inadvertent True ↔ ¬deliberate ∨ ¬inadvertent := by
  unfold doubtfulMisuse at *
  grind

end Talmud.DoubtfulMisuse
