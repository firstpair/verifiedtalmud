import VerifiedTalmud.Catalog

namespace Talmud.DoublePriceMarket
open Catalog

/- SOURCE: Bava Kamma 115a:20.
MODELING: Count purchases at value and purchases at two hundred for an item worth one hundred. Count the face value of qualifying payments, not actual compensation. -/

def bill (fair : Nat) (doubled : Nat) (total : Nat) := total=100*fair+200*doubled

def sheshet (p : Person) (fair : Nat) (protectedSum : Nat) := p=«rav-sheshet» ∧ protectedSum=100*fair

def ravaView (p : Person) (fair : Nat) (doubled : Nat) (protectedSum : Nat) := p=rava ∧ protectedSum=100*fair+200*doubled

theorem exposedPremiumPurchases (fair : Nat) (doubled : Nat) (total : Nat) (protectedSum : Nat) : bill fair doubled total → sheshet «rav-sheshet» fair protectedSum → total-protectedSum=200*doubled := by
  unfold bill sheshet at *
  grind

theorem mixedMarketAgreement (fair : Nat) (doubled : Nat) (protectedSum : Nat) : ravaView rava fair doubled protectedSum → (sheshet «rav-sheshet» fair protectedSum ↔ doubled=0) := by
  unfold sheshet ravaView at *
  grind

end Talmud.DoublePriceMarket
