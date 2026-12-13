import VerifiedTalmud.Catalog

namespace Talmud.StrictReports
open Catalog

/- SOURCE: Niddah 36a:16–17.
MODELING: Compare Ashi’s adoption of Rav in either direction with the report adopting both stringent outcomes. The flags describe the rulings on the same case. -/

def strictReports (p : Person) (ravStrict : Prop) (leviStrict : Prop) := p=«rav-ashi» ∧ (¬ravStrict ∧ (ravStrict ∨ leviStrict))

theorem criterion (ravStrict : Prop) (leviStrict : Prop) : strictReports «rav-ashi» ravStrict leviStrict ↔ ¬ravStrict ∧ leviStrict := by
  unfold strictReports at *
  grind

theorem consequence (ravStrict : Prop) (leviStrict : Prop) : ¬strictReports «rav-ashi» ravStrict leviStrict ↔ (leviStrict → ravStrict) := by
  unfold strictReports at *
  grind

end Talmud.StrictReports
