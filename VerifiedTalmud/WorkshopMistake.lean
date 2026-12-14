import VerifiedTalmud.Catalog

namespace Talmud.WorkshopMistake
open Catalog

/- SOURCE: Bava Batra 46a:5–7.
MODELING: Test temporary use of an exchanged cloak before collection by the other customer. Personal means handed over by the craftsman himself. -/

def useCase (shop : Prop) (personal : Prop) (generic : Prop) := shop ∧ personal ∧ generic

theorem identifyingTheSpeaker (shop : Prop) (personal : Prop) (generic : Prop) : shop → generic → ¬useCase shop personal generic → ¬personal := by
  unfold useCase at *
  grind

theorem effectOfWording (shop : Prop) (personal : Prop) : ¬(useCase shop personal True ↔ useCase shop personal False) ↔ shop ∧ personal := by
  unfold useCase at *
  grind

end Talmud.WorkshopMistake
