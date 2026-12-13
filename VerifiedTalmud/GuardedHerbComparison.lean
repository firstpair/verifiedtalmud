import VerifiedTalmud.Catalog

namespace Talmud.GuardedHerbComparison
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:1:4.
MODELING: Restrict to guarded herbs and the two stated locations. Compare the proposed asymmetric treatment with the answer treating both groups alike. -/

def answer (courtyard : Prop) := courtyard

def hypothesis (courtyard : Prop) (firstGroup : Prop) := courtyard ∧ firstGroup

theorem locationVersusSpecies (courtyard : Prop) (firstGroup : Prop) : answer courtyard ∧ ¬hypothesis courtyard firstGroup ↔ courtyard ∧ ¬firstGroup := by
  unfold answer hypothesis at *
  grind

theorem gardenCannotDecide (courtyard : Prop) : ¬(hypothesis courtyard True ↔ hypothesis courtyard False) ↔ answer courtyard := by
  unfold answer hypothesis at *
  grind

end Talmud.GuardedHerbComparison
