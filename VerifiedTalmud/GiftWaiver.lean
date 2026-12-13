import VerifiedTalmud.Catalog

namespace Talmud.GiftWaiver
open Catalog

/- SOURCE: Nedarim 63b:6.
MODELING: Meir requires delivery of the stipulated kor and two barrels. Compare the sages' acceptance of deemed receipt, counting at least the stipulated amounts. -/

def giftWaiver (p : Person) (wheat : Nat) (wine : Nat)  := p=«rabbi-meir» ∧ (1≤wheat ∧ 2≤wine)

theorem criterion (wheat : Nat) (wine : Nat) (waived : Prop) : (giftWaiver «rabbi-meir» wheat wine ∨ waived) ∧ ¬giftWaiver «rabbi-meir» wheat wine ↔ waived ∧ (wheat=0 ∨ wine<2) := by
  unfold giftWaiver at *
  grind

theorem consequence (wheat : Nat) (wine : Nat)  : ¬giftWaiver «rabbi-meir» wheat wine ∧ giftWaiver «rabbi-meir» wheat (wine+1) ↔ 1≤wheat ∧ wine=1 := by
  unfold giftWaiver at *
  grind

end Talmud.GiftWaiver
