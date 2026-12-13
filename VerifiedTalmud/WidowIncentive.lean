import VerifiedTalmud.Catalog

namespace Talmud.WidowIncentive
open Catalog
set_option autoImplicit false

def permitted (p : Person) (r t : Prop) := ¬r ∧ ((p=«rabbi-tarfon» ∧ t) ∨ (p=«rabbi-akiva» ∧ ¬t))

theorem transfer (r t : Prop) (x : permitted «rabbi-tarfon» r t) : permitted «rabbi-akiva» r (¬t) ∧ ¬permitted «rabbi-akiva» (¬r) t := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold permitted at *
  grind

theorem agreement (r t : Prop) : (permitted «rabbi-tarfon» r t ∨ permitted «rabbi-akiva» r t) ↔ ¬r := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold permitted at *
  grind

end Talmud.WidowIncentive
