import VerifiedTalmud.Catalog

namespace Talmud.WaiverReports
open Catalog
set_option autoImplicit false

def dispute (p : Person) (g d : Prop) := p=«shmuel-(amora)» ∧ (d ↔ ¬g) ∨ p=«rava» ∧ (d ↔ g)

theorem separate (g d : Prop) : ((d ↔ g) ↔ dispute «rava» g d) ∧ (¬(d ↔ g) ↔ dispute «shmuel-(amora)» g d) := by
  have distinct : «shmuel-(amora)» ≠ «rava» := by decide
  unfold dispute at *
  grind

theorem swap (g d : Prop) : (dispute «shmuel-(amora)» g d ↔ dispute «rava» (¬g) d) ∧ ¬(dispute «shmuel-(amora)» g d ∧ dispute «rava» g d) := by
  have distinct : «shmuel-(amora)» ≠ «rava» := by decide
  unfold dispute at *
  grind

end Talmud.WaiverReports
