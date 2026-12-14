import VerifiedTalmud.Catalog

namespace Talmud.SettledVow
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 1:5:4.
MODELING: Take the final account of Shimon the Just's reluctance as a projected chain of risks, not an inevitable psychological claim. Compare the shepherd's considered intent. -/

def concern (p : Person) (haste : Prop) (regret : Prop) (risk : Prop) := p=«shimon-hatzaddik» ∧ (haste → regret) ∧ (regret → risk)

def exampleCase (haste : Prop) (settled : Prop) := settled ∧ ¬haste

theorem propagation (haste : Prop) (regret : Prop) (risk : Prop) : concern «shimon-hatzaddik» haste regret risk → ¬risk → ¬regret ∧ ¬haste := by
  unfold concern at *
  grind

theorem limitOfTheExplanation (haste : Prop) (settled : Prop) : exampleCase haste settled → concern «shimon-hatzaddik» haste False True ∧ concern «shimon-hatzaddik» haste False False := by
  unfold concern exampleCase at *
  grind

end Talmud.SettledVow
