import VerifiedTalmud.Catalog

namespace Talmud.ScholarDisclosure
open Catalog

/- SOURCE: Nedarim 62a:10.
MODELING: Treat the wealth answer in Tarfon’s story as a reason to prefer payment even within Rava’s emergency allowance. Do not turn preference into legal prohibition. -/

def available (p : Person) (unknown : Prop) (need : Prop) := p=rava ∧ unknown ∧ need

def preferPayment (p : Person) (need : Prop) (canPay : Prop) := p=«rabbi-tarfon» ∧ need ∧ canPay

theorem compatibleRecommendations (unknown : Prop) (need : Prop) (canPay : Prop) : available rava unknown need ∧ preferPayment «rabbi-tarfon» need canPay ↔ unknown ∧ need ∧ canPay := by
  unfold available preferPayment at *
  grind

theorem noAlternative (unknown : Prop) (need : Prop) (canPay : Prop) : available rava unknown need → (¬preferPayment «rabbi-tarfon» need canPay ↔ ¬canPay) := by
  unfold available preferPayment at *
  grind

end Talmud.ScholarDisclosure
