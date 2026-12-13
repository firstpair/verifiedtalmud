import VerifiedTalmud.Catalog

namespace Talmud.WholeGiftException
open Catalog

/- SOURCE: Chullin 94a:19.
MODELING: Use only the two recipient classes in this baraita. Consider duty before sending, without asserting the recipient may eat. -/

def rule (cut : Prop) (colleague : Prop) (removeDuty : Prop) := removeDuty ↔ cut ∧ colleague

theorem negativeEvidence (cut : Prop) (colleague : Prop) (removeDuty : Prop) : rule cut colleague removeDuty → cut → (¬removeDuty ↔ ¬colleague) := by
  unfold rule at *
  grind

theorem whichGiftsDistinguishRecipients (cut : Prop) (colleague : Prop) (removeDuty : Prop) : rule cut colleague removeDuty → ∀ other : Prop, rule cut (¬colleague) other → (¬(other ↔ removeDuty) ↔ cut) := by
  unfold rule at *
  grind

end Talmud.WholeGiftException
