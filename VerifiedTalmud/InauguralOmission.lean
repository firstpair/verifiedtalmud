import VerifiedTalmud.Catalog

namespace Talmud.InauguralOmission
open Catalog

/- SOURCE: Yoma 4b:12–14.
MODELING: Yohanan is identified from the unanswered challenge. Partition written omissions into details indispensable for later generations and those peculiar to inauguration. -/

def strict (p : Person) (missedLasting : Prop) (missedOnly : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬missedLasting ∧ ¬missedOnly

def ordinary (missedLasting : Prop) := ¬missedLasting

theorem distinguishingOmission (missedLasting : Prop) (missedOnly : Prop) : ¬(strict «rabbi-yochanan-b-napacha» missedLasting missedOnly ↔ ordinary missedLasting) ↔ ¬missedLasting ∧ missedOnly := by
  unfold strict ordinary at *
  grind

theorem partialRepair (missedLasting : Prop) (missedOnly : Prop) : missedLasting → ¬strict «rabbi-yochanan-b-napacha» missedLasting missedOnly ∧ (strict «rabbi-yochanan-b-napacha» False missedOnly ↔ ¬missedOnly) := by
  unfold strict at *
  grind

end Talmud.InauguralOmission
