import VerifiedTalmud.Catalog

namespace Talmud.BowReason
open Catalog
set_option autoImplicit false

def bow (p : Person) (i d b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((b ↔ i ∨ d) ∧ ¬d)

theorem classification (i d b : Prop) (x : bow «rabbi-yehudah-b-ilai» i d b) (h : b) : i ∧ ¬d := by
  unfold bow at *
  grind

theorem contrast (i d : Prop) : (bow «rabbi-yehudah-b-ilai» i d True ∨ bow «rabbi-yehudah-b-ilai» i d False) ↔ ¬d := by
  unfold bow at *
  grind

end Talmud.BowReason
