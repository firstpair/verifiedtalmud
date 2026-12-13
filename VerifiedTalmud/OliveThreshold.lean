import VerifiedTalmud.Catalog

namespace Talmud.OliveThreshold
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 2:1:7.
MODELING: Contrast Rav’s size floor and a reading of the supporting baraita allowing any positive amount. No conclusion about multiplying by beneficiaries. -/

def minimum (p : Person) (amount : Nat) (olive : Nat) := p=rav ∧ olive≤amount

def positiveSize (amount : Nat) := 0<amount

theorem smallRemainder (amount : Nat) (olive : Nat) : positiveSize amount ∧ ¬minimum rav amount olive ↔ 0<amount ∧ amount<olive := by
  unfold minimum positiveSize at *
  grind

theorem lossWindow (amount : Nat) (olive : Nat) (loss : Nat) : minimum rav amount olive → (positiveSize (amount-loss) ∧ ¬minimum rav (amount-loss) olive ↔ amount-olive<loss ∧ loss<amount) := by
  unfold minimum positiveSize at *
  grind

end Talmud.OliveThreshold
