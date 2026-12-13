import VerifiedTalmud.Catalog

namespace Talmud.SilentTransfer
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (c e : Prop) := p=«rabbi-yose-b-chalafta» ∧ (c ∨ e) ∨ p=«rabbi-yehudah-b-ilai» ∧ e

theorem contrast (c e : Prop) : (sufficient «rabbi-yose-b-chalafta» c e ∧ ¬sufficient «rabbi-yehudah-b-ilai» c e) ↔ c ∧ ¬e := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold sufficient at *
  grind

theorem agreement (c e : Prop) : (sufficient «rabbi-yose-b-chalafta» c e ↔ sufficient «rabbi-yehudah-b-ilai» c e) ↔ (c → e) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold sufficient at *
  grind

end Talmud.SilentTransfer
