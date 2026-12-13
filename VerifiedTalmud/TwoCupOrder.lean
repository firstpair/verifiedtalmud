import VerifiedTalmud.Catalog

namespace Talmud.TwoCupOrder
open Catalog
set_option autoImplicit false

def sequence (a b l : Prop) := ((a ∧ b ∧ l) ∨ (a ∧ ¬b ∧ l) ∨ (¬a ∧ ¬l))

theorem first (a b l : Prop) (x : sequence a b l) : (l ↔ a) ∧ sequence a (¬b) l := by
  unfold sequence at *
  grind

theorem reverse (a b l : Prop) (x : sequence a b l) : (sequence b a l ↔ (a ↔ b)) ∧ (sequence b a (¬l) ↔ ¬(a ↔ b)) := by
  unfold sequence at *
  grind

end Talmud.TwoCupOrder
