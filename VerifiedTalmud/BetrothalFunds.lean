import VerifiedTalmud.Catalog

namespace Talmud.BetrothalFunds
open Catalog
set_option autoImplicit false

def effective (p : Person) (treasury deliberate : Prop) :=
  (p = «rabbi-meir» ∧ treasury ∧ deliberate) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ (treasury ↔ ¬deliberate))

theorem conflict (treasury deliberate : Prop) :
    ¬(effective «rabbi-meir» treasury deliberate ∧ effective «rabbi-yehudah-b-ilai» treasury deliberate) := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold effective
  grind

theorem bothFail (treasury deliberate : Prop) :
    (¬effective «rabbi-meir» treasury deliberate ∧ ¬effective «rabbi-yehudah-b-ilai» treasury deliberate) ↔
    ¬treasury ∧ ¬deliberate := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold effective
  grind

end Talmud.BetrothalFunds
