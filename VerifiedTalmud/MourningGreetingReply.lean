import VerifiedTalmud.Catalog

namespace Talmud.MourningGreetingReply
open Catalog

/- SOURCE: Moed Katan 21b:11–13.
MODELING: Use the answer distinguishing an uninformed greeter from permission to initiate. Early denotes the initial three days. Later replies are possible but not required. No unique identification of Idi bar Avin assumed. -/

def explanation (knows : Prop) (greeted : Prop) := greeted → ¬knows

def periodRule (early : Prop) (greeted : Prop) (replies : Prop) (informs : Prop) := early ∧ greeted → informs ∧ ¬replies

theorem informedResponse (knows : Prop) (early : Prop) (greeted : Prop) (replies : Prop) (informs : Prop) : explanation knows greeted → periodRule early greeted replies informs → greeted → replies → ¬knows ∧ ¬early := by
  unfold explanation periodRule at *
  grind

theorem whenSilenceRequiresNotice (knows : Prop) (early : Prop) (greeted : Prop) (replies : Prop) (informs : Prop) : greeted → early → ¬replies → (explanation knows greeted ∧ periodRule early greeted replies informs ↔ ¬knows ∧ informs) := by
  unfold explanation periodRule at *
  grind

end Talmud.MourningGreetingReply
