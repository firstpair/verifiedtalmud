import VerifiedTalmud.Catalog

namespace Talmud.FellowException
open Catalog

/- SOURCE: Niddah 33b:7–9.
MODELING: Reconstruct Pappa’s suggested distinction in the disputed garment case. Ordinary means within the second text’s unlearned-person category. No general rule for other kinds of doubt. -/

def reply (p : Person) (fellow : Prop) (ordinary : Prop) := p=«rav-pappa» ∧ fellow ∧ (fellow → ¬ordinary)

def reports (ordinary : Prop) (burn : Prop) := ¬burn ∧ (ordinary → burn)

theorem conditionOfReconciliation (ordinary : Prop) (burn : Prop) : reports ordinary burn ↔ ¬burn ∧ ¬ordinary := by
  unfold reports at *
  grind

theorem sufficientButNotForced (fellow : Prop) (ordinary : Prop) (burn : Prop) : (reply «rav-pappa» fellow ordinary → ¬burn → reports ordinary burn) ∧ (reports False False ∧ ¬reply «rav-pappa» False False) := by
  unfold reply reports at *
  grind

end Talmud.FellowException
