import VerifiedTalmud.Catalog

namespace Talmud.VirtualEnclosures
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 3:3:8.
MODELING: Zeira reports a contrast about treating absent walls as standing. Model only the effect of that obstacle on redemption and leave the elder’s designation open. -/

def obstacle (p : Person) (inside : Prop) (virtual : Prop) := p=«rav-zera» ∧ inside ∧ virtual

def test (inside : Prop) (virtual : Prop) (mayRedeem : Prop) := mayRedeem ↔ ¬(inside ∧ virtual)

theorem transferOutside (virtual : Prop) : ¬obstacle «rav-zera» False virtual ∧ test False virtual True := by
  unfold obstacle test at *
  grind

theorem inferPosition (inside : Prop) (virtual : Prop) (mayRedeem : Prop) : inside → test inside virtual mayRedeem → (mayRedeem ↔ ¬virtual) ∧ (¬mayRedeem ↔ obstacle «rav-zera» inside virtual) := by
  unfold obstacle test at *
  grind

end Talmud.VirtualEnclosures
