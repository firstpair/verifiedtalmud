import VerifiedTalmud.Catalog

namespace Talmud.MessengerPosition
open Catalog
set_option autoImplicit false

def liable (p : Person) (messenger plannedFront actualFront : Prop) :=
  (p = «rabbi-yehudah-b-ilai» ∧ messenger) ∨ (plannedFront → actualFront)

theorem extra (m a b : Prop) : (liable «rabbi-yehudah-b-ilai» m a b ∧ ¬liable «rabbi-yehudah-b-ilai» False a b) ↔ m ∧ a ∧ ¬b := by
  unfold liable at *
  grind

theorem reverse (m a b : Prop) :
    (liable «rabbi-yehudah-b-ilai» m a b ↔ liable «rabbi-yehudah-b-ilai» m b a) ↔ m ∨ (a ↔ b) := by
  unfold liable at *
  grind

end Talmud.MessengerPosition
