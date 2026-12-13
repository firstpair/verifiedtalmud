import VerifiedTalmud.Catalog

namespace Talmud.OathAmplification
open Catalog

/- SOURCE: Shevuot 25a:19–20.
MODELING: Within otherwise eligible utterances, distinguish the literal future benefit or harm test, Ishmael's extension beyond that content, and Akiva's further extension to the past. -/

def literal (future : Prop) (benefitOrHarm : Prop) := future ∧ benefitOrHarm

def firstScope (p : Person) (future : Prop) := p=«rabbi-yishmael-b-elisha» ∧ future

def bothTimes (p : Person) (future : Prop) := p=Person.akiva ∧ (future ∨ ¬future)

theorem firstExpansion (future : Prop) (benefitOrHarm : Prop) : firstScope «rabbi-yishmael-b-elisha» future ∧ ¬literal future benefitOrHarm ↔ future ∧ ¬benefitOrHarm := by
  unfold literal firstScope at *
  grind

theorem separatingTwoExpansions (future : Prop) (benefitOrHarm : Prop) : bothTimes Person.akiva future → ¬literal future benefitOrHarm → ((firstScope «rabbi-yishmael-b-elisha» future ∨ benefitOrHarm) ↔ (future ↔ ¬benefitOrHarm)) := by
  unfold literal firstScope bothTimes at *
  grind

end Talmud.OathAmplification
