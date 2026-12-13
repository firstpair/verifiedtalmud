import VerifiedTalmud.Catalog

namespace Talmud.UntithedPresumption
open Catalog

/- SOURCE: Avodah Zarah 41b:10–13.
MODELING: Treat the two replies to the objection as alternative certainty profiles, not claims about the produce itself. The first takes the presumption attributed to Hanina Hozaa to settle the latter question. -/

def firstReply (initialCertain : Prop) (laterCertain : Prop) := initialCertain ∧ laterCertain

def secondReply (initialCertain : Prop) (laterCertain : Prop) := ¬initialCertain ∧ ¬laterCertain

def challenge (initialCertain : Prop) (laterCertain : Prop) := initialCertain ∧ ¬laterCertain

theorem matchedLevels (initialCertain : Prop) (laterCertain : Prop) : (firstReply initialCertain laterCertain ∨ secondReply initialCertain laterCertain) ↔ (initialCertain ↔ laterCertain) ∧ ¬challenge initialCertain laterCertain := by
  unfold firstReply secondReply challenge at *
  grind

theorem limitsOfTheReplies (initialCertain : Prop) (laterCertain : Prop) : ¬challenge initialCertain laterCertain ∧ ¬firstReply initialCertain laterCertain ∧ ¬secondReply initialCertain laterCertain ↔ ¬initialCertain ∧ laterCertain := by
  unfold firstReply secondReply challenge at *
  grind

end Talmud.UntithedPresumption
