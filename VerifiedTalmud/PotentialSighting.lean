import VerifiedTalmud.Catalog

namespace Talmud.PotentialSighting
open Catalog

/- SOURCE: Niddah 72a:13–16.
MODELING: Huna’s reading of the school of Shammai after immersion extends the rule for bedding to a potential sighting. Compare the narrower actual-sighting objection, without equating day twelve with an ordinary second day. -/

def affected (p : Person) (actual possible : Prop) := p=«rav-huna» ∧ (actual ∨ possible)

theorem extension (a b : Prop) : affected «rav-huna» a b ∧ ¬a ↔ b ∧ ¬a := by
  unfold affected at *
  grind

theorem irrelevant (b : Prop) : (affected «rav-huna» True b ↔ affected «rav-huna» False b) ↔ b := by
  unfold affected at *
  grind

end Talmud.PotentialSighting
