import VerifiedTalmud.Catalog

namespace Talmud.BreachContinuity
open Catalog
set_option autoImplicit false

def permission (p : Person) (c f : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ c ∧ ¬f) ∨ (p=«rabbi-yose-b-chalafta» ∧ (c → f))

theorem dispute (c f : Prop) : (permission «rabbi-yehudah-b-ilai» c f ↔ ¬permission «rabbi-yose-b-chalafta» c f) ∧ ¬(permission «rabbi-yehudah-b-ilai» c f ∧ permission «rabbi-yose-b-chalafta» c f) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold permission at *
  grind

theorem future (c f : Prop) (x : permission «rabbi-yose-b-chalafta» c f) (h : ¬f) : ¬c ∧ ¬permission «rabbi-yehudah-b-ilai» c f := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold permission at *
  grind

end Talmud.BreachContinuity
