import VerifiedTalmud.Catalog

namespace Talmud.StrapContact
open Catalog
set_option autoImplicit false

def touch (p : Person) (b t : Prop) := (p=«rabbi-shimon-b-yehudah» ∧ b) ∨ (p=«rabbi-zakkai» ∧ t)

theorem strap (b t : Prop) (h : ¬b) (k : ¬t) : ¬touch «rabbi-shimon-b-yehudah» b t ∧ ¬touch «rabbi-zakkai» b t := by
  have distinct : «rabbi-shimon-b-yehudah» ≠ «rabbi-zakkai» := by decide
  unfold touch at *
  grind

theorem distinctTouch (b t : Prop) : (touch «rabbi-shimon-b-yehudah» b t ∧ ¬touch «rabbi-zakkai» b t) ↔ b ∧ ¬t := by
  have distinct : «rabbi-shimon-b-yehudah» ≠ «rabbi-zakkai» := by decide
  unfold touch at *
  grind

end Talmud.StrapContact
