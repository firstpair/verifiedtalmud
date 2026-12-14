import VerifiedTalmud.Catalog

namespace Talmud.SustenanceReportsReversed
open Catalog
set_option autoImplicit false

def reports (p : Person) (r i : Prop) := (p=«rav-dimi» ∧ r ∧ ¬i) ∨ (p=«ravin» ∧ i ∧ ¬r)

theorem common (r i : Prop) (h : reports «rav-dimi» r i ∨ reports «ravin» r i) : r≠i ∧ ¬(r ∧ i) := by
  have distinct : «rav-dimi» ≠ «ravin» := by decide
  unfold reports at *
  grind

theorem identify (r i : Prop) (h : r≠i) : (reports «rav-dimi» r i ↔ r) ∧ (reports «ravin» r i ↔ i) := by
  have distinct : «rav-dimi» ≠ «ravin» := by decide
  unfold reports at *
  grind

end Talmud.SustenanceReportsReversed
