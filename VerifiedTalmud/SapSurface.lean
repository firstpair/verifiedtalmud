import VerifiedTalmud.Catalog

namespace Talmud.SapSurface
open Catalog
set_option autoImplicit false

def herb (p : Person) (s f : Prop) := p=«rabbi-yehudah-b-ilai» ∧ s ∨ p=«rabbi-yohanan-b-berokah» ∧ f

theorem both (s f : Prop) : (herb «rabbi-yehudah-b-ilai» s f ∧ herb «rabbi-yohanan-b-berokah» s f) ↔ s ∧ f := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yohanan-b-berokah» := by decide
  unfold herb at *
  grind

theorem separate (s f : Prop) : (herb «rabbi-yehudah-b-ilai» s f ↔ ¬herb «rabbi-yohanan-b-berokah» s f) ↔ (s ↔ ¬f) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yohanan-b-berokah» := by decide
  unfold herb at *
  grind

end Talmud.SapSurface
