import VerifiedTalmud.Catalog

namespace Talmud.DistrictWitnesses
open Catalog
set_option autoImplicit false

def declare (p : Person) (w a : Prop) := (p=«rabbah-b-nachmani» ∧ (¬w ∨ a)) ∨ (p=«rava» ∧ ¬w)

theorem gap (w a : Prop) : (declare «rabbah-b-nachmani» w a ∧ ¬declare «rava» w a) ↔ w ∧ a := by
  have distinct : «rabbah-b-nachmani» ≠ «rava» := by decide
  unfold declare at *
  grind

theorem district (w a : Prop) (x : declare «rava» w a) : declare «rabbah-b-nachmani» w False ∧ declare «rabbah-b-nachmani» w True := by
  have distinct : «rabbah-b-nachmani» ≠ «rava» := by decide
  unfold declare at *
  grind

end Talmud.DistrictWitnesses
