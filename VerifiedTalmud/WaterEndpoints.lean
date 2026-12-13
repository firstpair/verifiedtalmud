import VerifiedTalmud.Catalog

namespace Talmud.WaterEndpoints
open Catalog
set_option autoImplicit false

def water (p : Person) (d n r : Prop) := (r ↔ ¬d) ∧ (p=«rabbi-yonatan» ∧ n ∨ p=«rabbi-elazar-b-pedat» ∧ (n ↔ ¬d))

theorem mixed (d n r : Prop) (x : water «rabbi-yonatan» d n r ∨ water «rabbi-elazar-b-pedat» d n r) (q : ¬(n ↔ r)) : d ∧ n ∧ ¬water «rabbi-elazar-b-pedat» d n r := by
  have distinct : «rabbi-yonatan» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold water at *
  grind

theorem both (d n r : Prop) : (water «rabbi-yonatan» d n r ∧ water «rabbi-elazar-b-pedat» d n r) ↔ ¬d ∧ n ∧ r := by
  have distinct : «rabbi-yonatan» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold water at *
  grind

end Talmud.WaterEndpoints
