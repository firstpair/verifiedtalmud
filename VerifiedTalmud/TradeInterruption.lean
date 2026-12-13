import VerifiedTalmud.Catalog

namespace Talmud.TradeInterruption
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:12:1.
MODELING: Separate Nehorai’s dependency claim about craft income from the hope he describes in old age. Model hope as compatible with interrupted trade. -/

def trade (p : Person) (afflicted : Prop) (unable : Prop) (supported : Prop) := p=«rabbi-nehorai» ∧ (afflicted ∧ unable → ¬supported)

def transfer (supported : Prop) (hope : Prop) := hope → supported

theorem mistakenTransfer (afflicted : Prop) (unable : Prop) (supported : Prop) (hope : Prop) : trade «rabbi-nehorai» afflicted unable supported → afflicted → unable → hope → ¬transfer supported hope := by
  unfold trade transfer at *
  grind

theorem scopeOfWarning (afflicted : Prop) (unable : Prop) (supported : Prop) : trade «rabbi-nehorai» afflicted unable supported → supported → afflicted → ¬unable := by
  unfold trade at *
  grind

end Talmud.TradeInterruption
