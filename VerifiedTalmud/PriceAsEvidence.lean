import VerifiedTalmud.Catalog

namespace Talmud.PriceAsEvidence
open Catalog

/- SOURCE: Bava Metzia 40b:8–9.
MODELING: Test Yehuda's inference from a price exceeding the yoke's value. Model the Sages' possible waiver as an unallocated excess consistent with a yoke alone. -/

def priceTest (p : Person) (price : Nat) (yoke : Nat) := p=«rabbi-yehudah-b-ilai» ∧ price>yoke

def alternative (price : Nat) (yoke : Nat) (extra : Nat) := price=yoke+extra

theorem sizeOfWaiver (price : Nat) (yoke : Nat) (extra : Nat) : priceTest «rabbi-yehudah-b-ilai» price yoke → alternative price yoke extra → extra>0 ∧ extra=price-yoke := by
  unfold priceTest alternative at *
  grind

theorem whyPriceAloneCanFail (price : Nat) (yoke : Nat) : priceTest «rabbi-yehudah-b-ilai» price yoke → price=200 → alternative 200 yoke (200-yoke) ∧ ¬alternative 200 yoke 0 := by
  unfold priceTest alternative at *
  grind

end Talmud.PriceAsEvidence
