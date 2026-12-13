import VerifiedTalmud.Catalog

namespace Talmud.MealInvitation
open Catalog
set_option autoImplicit false

def excluded (e m : Prop) := e ∧ ¬m

theorem distinction (e m : Prop) : e ∧ ¬excluded e m ↔ e ∧ m := by
  unfold excluded at *
  grind

theorem independent (e m : Prop) (x : excluded e m) : e ∧ ¬excluded e True ∧ ¬m := by
  unfold excluded at *
  grind

end Talmud.MealInvitation
