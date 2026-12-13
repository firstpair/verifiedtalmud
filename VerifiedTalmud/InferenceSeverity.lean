import VerifiedTalmud.Catalog

namespace Talmud.InferenceSeverity
open Catalog

/- SOURCE: Menachot 17b:4–5.
MODELING: Zeira tests the biblical interpretation against the report of no karet. Apply the inference only within a single tannaitic account. Asi distinguishes accounts. -/

def inferenceSeverity (p : Person) (same : Prop) (biblical : Prop) (karet : Prop) := p=«rav-zera» ∧ (same → biblical → karet)

theorem criterion (same : Prop) : inferenceSeverity «rav-zera» same True False ↔ ¬same := by
  unfold inferenceSeverity at *
  grind

theorem consequence (biblical : Prop) : inferenceSeverity «rav-zera» True biblical False ↔ ¬biblical := by
  unfold inferenceSeverity at *
  grind

end Talmud.InferenceSeverity
