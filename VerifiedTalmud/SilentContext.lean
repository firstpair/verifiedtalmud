import VerifiedTalmud.Catalog

namespace Talmud.SilentContext
open Catalog
set_option autoImplicit false

def enough (p : Person) (c e : Prop) := c ∧ (p=«rabbi-yose-b-chalafta» ∨ p=«rabbi-yehudah-b-ilai» ∧ e)

theorem silent (c e : Prop) : enough «rabbi-yose-b-chalafta» c e ∧ ¬enough «rabbi-yehudah-b-ilai» c e ↔ c ∧ ¬e := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold enough at *
  grind

theorem agreement (c e : Prop) : enough «rabbi-yose-b-chalafta» c e ∧ enough «rabbi-yehudah-b-ilai» c e ↔ c ∧ e := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold enough at *
  grind

end Talmud.SilentContext
