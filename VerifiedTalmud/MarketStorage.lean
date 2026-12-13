import VerifiedTalmud.Catalog

namespace Talmud.MarketStorage
open Catalog

/- SOURCE: Bava Batra 90b:7.
MODELING: Read Rav’s own-produce allowance with the market and spice distinctions. Restrict to the two origins and food classes discussed here. -/

def test (p : Person) (staple : Prop) (market : Prop) (allowed : Prop) := p=rav ∧ (allowed ↔ ¬market ∨ ¬staple)

theorem reasonInferred (staple : Prop) (market : Prop) (allowed : Prop) : test rav staple market allowed → ¬allowed → market ∧ staple := by
  unfold test at *
  grind

theorem sensitiveCommodity (staple : Prop) : test rav staple False True ∧ ¬test rav staple True True ↔ staple := by
  unfold test at *
  grind

end Talmud.MarketStorage
