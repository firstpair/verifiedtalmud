import VerifiedTalmud.Catalog

namespace Talmud.TwilightCoverageDistinction
open Catalog

/- SOURCE: Niddah 53a:9–12.
MODELING: Compare the proposed demand for examination in both twilight periods with the reply's distinction between no examination and the earlier period alone. Restrict the reply to these two possibilities. -/

def broad (first : Prop) (second : Prop) := ¬(first ∧ second)

def neither (p : Person) (first : Prop) (second : Prop) := p=rabi ∧ ¬first ∧ ¬second

theorem additionalCases (first : Prop) (second : Prop) : broad first second ∧ ¬neither rabi first second ↔ (first ↔ ¬second) := by
  unfold broad neither at *
  grind

theorem earlierPeriodOnly (second : Prop) : ¬second → broad True second ∧ broad False second ∧ ¬neither rabi True second ∧ neither rabi False second := by
  unfold broad neither at *
  grind

end Talmud.TwilightCoverageDistinction
