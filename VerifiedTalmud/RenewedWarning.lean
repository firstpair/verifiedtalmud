import VerifiedTalmud.Catalog

namespace Talmud.RenewedWarning
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:6:2.
MODELING: Yannai distinguishes the ability to withdraw a prior warning from the question whether divorce itself counts as withdrawal. Consider the first remarriage scenario with no intervening event and no separate express waiver. -/

def effective (p : Person) (waived : Prop) (renewed : Prop) := p=«rabbi-yannai» ∧ (¬waived ∨ renewed)

theorem criterion (waived : Prop) (renewed : Prop) : (effective «rabbi-yannai» waived renewed ↔ effective «rabbi-yannai» (¬waived) renewed) ↔ renewed := by
  unfold effective at *
  grind

theorem consequence (waived : Prop) (renewed : Prop) : ¬effective «rabbi-yannai» waived renewed ↔ waived ∧ ¬renewed := by
  unfold effective at *
  grind

end Talmud.RenewedWarning
