import VerifiedTalmud.Catalog

namespace Talmud.ArkLengthReserve
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 6:1:11–12.
MODELING: Use quarter handbreadths. Preserve the stated total tablet span of twelve handbreadths without fixing variant tablet orientations. Deduct two half-hand walls or two single-finger walls respectively. -/

def six (p : Person) (tabletSpan : Nat) (space : Nat) := p=«rabbi-yochanan-b-napacha» ∧ tabletSpan+4+space=60

def five (p : Person) (tabletSpan : Nat) (space : Nat) := p=«rabbi-shimon-b-lakish» ∧ tabletSpan+2+space=50

theorem constantAdvantage (tabletSpan : Nat) (space : Nat) : five «rabbi-shimon-b-lakish» tabletSpan space → six «rabbi-yochanan-b-napacha» tabletSpan (space+8) := by
  unfold six five at *
  grind

theorem scrollSpace (space : Nat) : six «rabbi-yochanan-b-napacha» 48 space ∧ five «rabbi-shimon-b-lakish» 48 0 ↔ space=8 := by
  unfold six five at *
  grind

end Talmud.ArkLengthReserve
