import VerifiedTalmud.Catalog

namespace Talmud.LaterForgiveness
open Catalog

/- SOURCE: Sanhedrin 57a:20–21.
MODELING: Pappa distinguishes the immediate loss below a peruta from later forgiveness. Compare two evaluation dates only, without resolving the subsequent objection. -/

def laterForgiveness (p : Person) (amount : Nat) (peruta : Nat) (forgiven : Prop) := p=«rav-pappa» ∧ (0<amount ∧ amount<peruta ∧ forgiven)

theorem criterion (amount : Nat) (peruta : Nat) (forgiven : Prop) (h : laterForgiveness «rav-pappa» amount peruta forgiven) : 2≤peruta := by
  unfold laterForgiveness at *
  grind

theorem consequence (peruta : Nat) (forgiven : Prop) : laterForgiveness «rav-pappa» (peruta-1) peruta forgiven ↔ 2≤peruta ∧ forgiven := by
  unfold laterForgiveness at *
  grind

end Talmud.LaterForgiveness
