import VerifiedTalmud.Catalog

namespace Talmud.DrinkAndPrayer
open Catalog
set_option autoImplicit false

def assessment (p : Person) (s k v : Prop) := p=«rabbah-b-rav-huna» ∧ (¬s ∧ (v ↔ k))

theorem notPermission (s k v : Prop) (x : assessment «rabbah-b-rav-huna» s k v) : (s ↔ v) ↔ ¬k := by
  unfold assessment at *
  grind

theorem inadmissible (s k v : Prop) (x : assessment «rabbah-b-rav-huna» s k v) : assessment «rabbah-b-rav-huna» s (¬k) (¬v) ∧ ¬ assessment «rabbah-b-rav-huna» s (¬k) v := by
  unfold assessment at *
  grind

end Talmud.DrinkAndPrayer
