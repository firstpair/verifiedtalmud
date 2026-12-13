import VerifiedTalmud.Catalog

namespace Talmud.ReadingInAbsence
open Catalog

/- SOURCE: Megillah 31b:4–5.
MODELING: For Abraham's question about the period without the Temple, treat recitation as sufficient for the stated credit and forgiveness. Neither a converse nor a rule for other periods is assumed. -/

def answer (p : Person) (temple : Prop) (read : Prop) (credited : Prop) (forgiven : Prop) := p=«abraham» ∧ (¬temple ∧ read → credited ∧ forgiven)

theorem diagnosticMismatch (temple : Prop) (read : Prop) (credited : Prop) (forgiven : Prop) : answer «abraham» temple read credited forgiven → ¬(credited ↔ forgiven) → temple ∨ ¬read := by
  unfold answer at *
  grind

theorem whyTheConditionMatters (read : Prop) : read → answer «abraham» True read False False ∧ ¬answer «abraham» False read False False := by
  unfold answer at *
  grind

end Talmud.ReadingInAbsence
