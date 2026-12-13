import VerifiedTalmud.Catalog

namespace Talmud.HebronReplyRoles
open Catalog

/- SOURCE: Yoma 28b:11–13.
MODELING: Encode speaker of the first line, mention of Hebron and final affirmative. Ground and roof exhaust speakers in the two reconstructions. The first line need not be interrogative. -/

def roof (questionRoof : Prop) (clarifyRoof : Prop) (yesRoof : Prop) := questionRoof ∧ ¬clarifyRoof ∧ yesRoof

def ground (questionRoof : Prop) (clarifyRoof : Prop) (yesRoof : Prop) := ¬questionRoof ∧ clarifyRoof ∧ ¬yesRoof

theorem sharedStructure (questionRoof : Prop) (clarifyRoof : Prop) (yesRoof : Prop) : (roof questionRoof clarifyRoof yesRoof ∨ ground questionRoof clarifyRoof yesRoof) ↔ (questionRoof ↔ yesRoof) ∧ (clarifyRoof ↔ ¬yesRoof) := by
  unfold roof ground at *
  grind

theorem identifyingTheReply (questionRoof : Prop) (clarifyRoof : Prop) (yesRoof : Prop) : (roof questionRoof clarifyRoof yesRoof ∨ ground questionRoof clarifyRoof yesRoof) → (roof questionRoof clarifyRoof yesRoof ↔ ¬clarifyRoof) ∧ (ground questionRoof clarifyRoof yesRoof ↔ clarifyRoof) := by
  unfold roof ground at *
  grind

end Talmud.HebronReplyRoles
