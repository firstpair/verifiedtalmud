import VerifiedTalmud.Catalog

namespace Talmud.PrideAnalogies
open Catalog

/- SOURCE: Sotah 4b:10–11.
MODELING: Yohanan transmits Shimon’s analogy and adds his own. Each is one-way and neither establishes literal wrongdoing. -/

def first (p : Person) (pride : Prop) (idolAnalogy : Prop) := p=«shimon-bar-yochai» ∧ (pride → idolAnalogy)

def second (p : Person) (pride : Prop) (denialAnalogy : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (pride → denialAnalogy)

theorem discordantAnalogies (pride : Prop) (idolAnalogy : Prop) (denialAnalogy : Prop) : first «shimon-bar-yochai» pride idolAnalogy → second «rabbi-yochanan-b-napacha» pride denialAnalogy → (idolAnalogy ↔ ¬denialAnalogy) → ¬pride := by
  unfold first second at *
  grind

theorem noReverseProof  : first «shimon-bar-yochai» False True ∧ second «rabbi-yochanan-b-napacha» False True := by
  unfold first second at *
  grind

end Talmud.PrideAnalogies
