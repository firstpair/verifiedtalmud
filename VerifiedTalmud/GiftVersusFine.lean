import VerifiedTalmud.Catalog

namespace Talmud.GiftVersusFine
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:5:3.
MODELING: Hisda distinguishes willingness to maintain the marriage. Track only immediate payment, with the alternative settlement obligation kept separate. -/

def immediate (p : Person) (amount : Nat) (continuing : Prop) := p=«rav-chisda» ∧ (0<amount ∧ ¬continuing)

theorem criterion (amount : Nat) (continuing : Prop) : immediate «rav-chisda» amount False ∧ ¬immediate «rav-chisda» amount continuing ↔ amount>0 ∧ continuing := by
  unfold immediate at *
  grind

theorem consequence (amount : Nat) (continuing : Prop) : ¬immediate «rav-chisda» amount continuing ↔ amount=0 ∨ continuing := by
  unfold immediate at *
  grind

end Talmud.GiftVersusFine
