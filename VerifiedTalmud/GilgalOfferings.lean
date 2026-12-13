import VerifiedTalmud.Catalog

namespace Talmud.GilgalOfferings
open Catalog
set_option autoImplicit false

def permitted (p : Person) (v n : Prop) := p=«rabbi-meir» ∧ (v ∨ n)

theorem difference (v n : Prop) : permitted «rabbi-meir» v n ∧ ¬v ↔ n ∧ ¬v := by
  unfold permitted at *
  grind

theorem counter (v n : Prop) (h : permitted «rabbi-meir» v n) : ¬(v ∧ n) ↔ ¬(v ↔ n) := by
  unfold permitted at *
  grind

end Talmud.GilgalOfferings
