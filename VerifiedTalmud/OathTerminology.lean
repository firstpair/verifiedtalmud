import VerifiedTalmud.Catalog

namespace Talmud.OathTerminology
open Catalog

/- SOURCE: Nedarim 80b:3–4.
MODELING: Ashi offers addition of an explicit oath term or inclusion within vows. Model textual coverage for a list containing oaths, leaving the legal merits separate. -/

def covers (p : Person) (explicitTerm : Prop) (broad : Prop) := p=«rav-ashi» ∧ (explicitTerm ∨ broad)

theorem criterion (explicitTerm : Prop) (broad : Prop) : covers «rav-ashi» True broad ∧ ¬covers «rav-ashi» explicitTerm broad ↔ ¬explicitTerm ∧ ¬broad := by
  unfold covers at *
  grind

theorem consequence (explicitTerm : Prop) (broad : Prop) : covers «rav-ashi» explicitTerm broad ∧ ¬(explicitTerm ∧ broad) ↔ ¬(explicitTerm ↔ broad) := by
  unfold covers at *
  grind

end Talmud.OathTerminology
