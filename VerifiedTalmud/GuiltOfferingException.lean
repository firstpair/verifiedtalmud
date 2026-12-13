import VerifiedTalmud.Catalog

namespace Talmud.GuiltOfferingException
open Catalog

/- SOURCE: Temurah 14a:9–12.
MODELING: Use the two final responses to the guilt offering objection. Both flags mean both sexes are possible within the indicated category. Shared refers to the individual and public domains for guilt offerings. -/

def restricted (shared : Prop) (guiltBoth : Prop) := shared → guiltBoth

def existential (guiltBoth : Prop) (peaceBoth : Prop) := guiltBoth ∨ peaceBoth

theorem compatibleReplies (shared : Prop) (guiltBoth : Prop) (peaceBoth : Prop) : ¬guiltBoth → (restricted shared guiltBoth ∧ existential guiltBoth peaceBoth ↔ ¬shared ∧ peaceBoth) := by
  unfold restricted existential at *
  grind

theorem existenceIsWeaker (shared : Prop) (guiltBoth : Prop) (peaceBoth : Prop) : existential guiltBoth peaceBoth ∧ ¬restricted shared guiltBoth ↔ shared ∧ ¬guiltBoth ∧ peaceBoth := by
  unfold restricted existential at *
  grind

end Talmud.GuiltOfferingException
