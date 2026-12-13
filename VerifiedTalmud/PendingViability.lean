import VerifiedTalmud.Catalog

namespace Talmud.PendingViability
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:1:4.
MODELING: Yudan’s inquiry and the cited waiting principle. Consider eligibility only after clarification and without a surviving child. No ruling on earlier rites. -/

def gate (p : Person) (known : Prop) (survives : Prop) (eligible : Prop) := p=«rabbi-yudan» ∧ (eligible → known ∧ ¬survives)

theorem pendingCase (known : Prop) (survives : Prop) (eligible : Prop) : gate «rabbi-yudan» known survives eligible → ¬known → ¬survives → ¬eligible := by
  unfold gate at *
  grind

theorem noSufficiency  : gate «rabbi-yudan» True False False ∧ gate «rabbi-yudan» True False True := by
  unfold gate at *
  grind

end Talmud.PendingViability
