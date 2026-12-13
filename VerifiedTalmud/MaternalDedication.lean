import VerifiedTalmud.Catalog

namespace Talmud.MaternalDedication
open Catalog
set_option autoImplicit false

def young (p : Person) (s o d : Prop) := p=«rabbi-yirmeyah» ∧ ((d → ¬s ∧ o) ∧ (¬d → s ∧ ¬o))

theorem inverse (s o d : Prop) (x : young «rabbi-yirmeyah» s o d) : (s ↔ ¬o) ∧ (o ↔ d) := by
  unfold young at *
  grind

theorem excluded (s o : Prop) : ¬young «rabbi-yirmeyah» s o True ∧ ¬young «rabbi-yirmeyah» s o False ↔ (s ↔ o) := by
  unfold young at *
  grind

end Talmud.MaternalDedication
