import VerifiedTalmud.Catalog

namespace Talmud.AgeAndAdornment
open Catalog

/- SOURCE: Moed Katan 9b:11–12.
MODELING: Treat the stated age categories as exhaustive and exclusive. Test Rav Huna bar Hinana's age restriction against Rav Hisda's rebuttal. Joy is a possible rationale rather than a further legal test. -/

def limit (p : Person) (young : Prop) := p=«rav-huna-b-chinana» ∧ young

def answer (p : Person) (young : Prop) (old : Prop) := p=«rav-chisda» ∧ (young ∨ old)

theorem excludedAge (young : Prop) (old : Prop) : ¬(young ↔ old) → (answer «rav-chisda» young old ∧ ¬limit «rav-huna-b-chinana» young ↔ old) := by
  unfold limit answer at *
  grind

theorem testingTheRationale (young : Prop) (old : Prop) (joy : Prop) : ¬(young ↔ old) → (answer «rav-chisda» young old ∧ joy ∧ ¬limit «rav-huna-b-chinana» young ↔ old ∧ joy) := by
  unfold limit answer at *
  grind

end Talmud.AgeAndAdornment
