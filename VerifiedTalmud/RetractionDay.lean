import VerifiedTalmud.Catalog

namespace Talmud.RetractionDay
open Catalog
set_option autoImplicit false

def permitted (p : Person) (i d n : Prop) := p=«rav» ∧ (n ∨ (i ∧ d))

theorem retraction (d n : Prop) : (permitted «rav» True d n ∧ ¬ permitted «rav» False d n) ↔ d ∧ ¬n := by
  unfold permitted at *
  grind

theorem uniform (i n : Prop) : (permitted «rav» i True n ↔ permitted «rav» i False n) ↔ ¬i ∨ n := by
  unfold permitted at *
  grind

end Talmud.RetractionDay
