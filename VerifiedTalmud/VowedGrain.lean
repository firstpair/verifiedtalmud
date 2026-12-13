import VerifiedTalmud.Catalog

namespace Talmud.VowedGrain
open Catalog
set_option autoImplicit false

def forbidden (p : Person) (dagan five piled : Prop) :=
  (p = «rabbi-meir» ∧ dagan ∧ piled) ∨ (p = «rabbi-yochanan-b-napacha» ∧ ¬dagan ∧ five)

theorem difference (f p : Prop) (h : f → p) :
    (forbidden «rabbi-meir» True f p ↔ forbidden «rabbi-yochanan-b-napacha» False f p) ↔ (p → f) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold forbidden at *
  grind

theorem witness (f p : Prop) : (forbidden «rabbi-meir» True f p ∧ ¬forbidden «rabbi-yochanan-b-napacha» False f p) ↔ p ∧ ¬f := by
  have distinct : «rabbi-meir» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold forbidden at *
  grind

end Talmud.VowedGrain
