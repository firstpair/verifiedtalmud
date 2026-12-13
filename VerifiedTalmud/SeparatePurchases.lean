import VerifiedTalmud.Catalog

namespace Talmud.SeparatePurchases
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:6:4.
MODELING: Rav’s no automatic transfer and the later independent-deal example. Restrict to the two specified acts of taking possession. -/

def separateDeals (cowDrawn : Prop) (donkeyDrawn : Prop) (cowBought : Prop) (donkeyBought : Prop) := (cowBought ↔ cowDrawn) ∧ (donkeyBought ↔ donkeyDrawn)

def noTransfer (p : Person) (cowDrawn : Prop) (donkeyDrawn : Prop) (cowBought : Prop) := p=rav ∧ (donkeyDrawn → ¬cowDrawn → ¬cowBought)

theorem notBarter (cowDrawn : Prop) (donkeyDrawn : Prop) (cowBought : Prop) (donkeyBought : Prop) : separateDeals cowDrawn donkeyDrawn cowBought donkeyBought → noTransfer rav cowDrawn donkeyDrawn cowBought := by
  unfold separateDeals noTransfer at *
  grind

theorem asymmetricCase (cowDrawn : Prop) (donkeyDrawn : Prop) (cowBought : Prop) (donkeyBought : Prop) : separateDeals cowDrawn donkeyDrawn cowBought donkeyBought → donkeyDrawn → ¬cowDrawn → donkeyBought ∧ ¬cowBought := by
  unfold separateDeals at *
  grind

end Talmud.SeparatePurchases
