import VerifiedTalmud.Catalog

namespace Talmud.StandingAndWalking
open Catalog
set_option autoImplicit false

def inspect (p : Person) (w i : Prop) := p=«rav» ∧ (i ↔ ¬w) ∨ p=«rav-chiya-b-ashi» ∧ i

theorem agreement (w i : Prop) : (inspect «rav» w i ∧ inspect «rav-chiya-b-ashi» w i) ↔ ¬w ∧ i := by
  have distinct : «rav» ≠ «rav-chiya-b-ashi» := by decide
  unfold inspect at *
  grind

theorem difference (w i : Prop) (x : inspect «rav» w i ∨ inspect «rav-chiya-b-ashi» w i) (y : ¬i) : w ∧ inspect «rav» w i := by
  have distinct : «rav» ≠ «rav-chiya-b-ashi» := by decide
  unfold inspect at *
  grind

end Talmud.StandingAndWalking
