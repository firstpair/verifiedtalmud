import VerifiedTalmud.Catalog

namespace Talmud.EyeException
open Catalog
set_option autoImplicit false

def barred (p : Person) (e b : Prop) := e ∨ (p=«rabbi-meir» ∧ b)

theorem dispute (e b : Prop) : barred «rabbi-meir» e b ∧ ¬barred «rabbi-yehudah-b-ilai» e b ↔ b ∧ ¬e := by
  have d : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold barred at *
  grind

theorem mask (e b : Prop) (h : barred «rabbi-yehudah-b-ilai» e b) : barred «rabbi-meir» e False ∧ barred «rabbi-yehudah-b-ilai» e False := by
  have d : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold barred at *
  grind

end Talmud.EyeException
