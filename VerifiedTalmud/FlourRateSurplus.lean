import VerifiedTalmud.Catalog

namespace Talmud.FlourRateSurplus
open Catalog

/- SOURCE: Menachot 90a:19.
MODELING: Use Yohanan's example at four seah per sela against three on the market. Compare equal payments and ignore rounding. -/

def rate (p : Person) (coins : Nat) (market : Nat) (contract : Nat) (surplus : Nat) := p=«rabbi-yochanan-b-napacha» ∧ market=3*coins ∧ contract=4*coins ∧ market+surplus=contract

theorem effectivePremium (coins : Nat) (market : Nat) (contract : Nat) (surplus : Nat) : rate «rabbi-yochanan-b-napacha» coins market contract surplus → market=3*surplus ∧ contract=4*surplus := by
  unfold rate at *
  grind

theorem recoveringPayment (coins : Nat) (market : Nat) (contract : Nat) (surplus : Nat) : rate «rabbi-yochanan-b-napacha» coins market contract surplus → ∀ c m n : Nat, rate «rabbi-yochanan-b-napacha» c m n surplus → c=coins := by
  unfold rate at *
  grind

end Talmud.FlourRateSurplus
