import VerifiedTalmud.Catalog

namespace Talmud.ImmersionDependence
open Catalog
set_option autoImplicit false

def report (p : Person) (c i t m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((t → c ∧ i) ∧ (¬t → m))

theorem trace (c i t m : Prop) (x : report «rabbi-yochanan-b-napacha» c i t m) (y : ¬c ∨ ¬i) : m ∧ ¬t := by
  unfold report at *
  grind

theorem limits : report «rabbi-yochanan-b-napacha» True True False True ∧ report «rabbi-yochanan-b-napacha» True True True False := by
  unfold report at *
  grind

end Talmud.ImmersionDependence
