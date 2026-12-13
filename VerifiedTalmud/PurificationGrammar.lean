import VerifiedTalmud.Catalog

namespace Talmud.PurificationGrammar
open Catalog

/- SOURCE: Berakhot 2b:2.
MODELING: Reconstruct Rabba bar Rav Sheila's objection using the predicted verb form and a two-reading assumption. Distinguish grammatical exclusion from selection of a positive reading. -/

def test (p : Person) (personal : Prop) (expectedForm : Prop) := p=«rabba-bar-sheila» ∧ (personal → expectedForm)

def options (personal : Prop) (day : Prop) := personal ∨ day

theorem elimination (personal : Prop) (day : Prop) (expectedForm : Prop) : test «rabba-bar-sheila» personal expectedForm → ¬expectedForm → options personal day → day ∧ ¬personal := by
  unfold test options at *
  grind

theorem costOfThePositiveConclusion (personal : Prop) (day : Prop) (expectedForm : Prop) : test «rabba-bar-sheila» personal expectedForm → ¬expectedForm → (options personal day ↔ day) := by
  unfold test options at *
  grind

end Talmud.PurificationGrammar
