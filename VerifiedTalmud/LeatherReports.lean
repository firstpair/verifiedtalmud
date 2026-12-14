import VerifiedTalmud.Catalog

namespace Talmud.LeatherReports
open Catalog
set_option autoImplicit false

def reports (c p b : Prop) := (c ∧ p ∧ (b → c → ¬p))

theorem bridge (c p b : Prop) (x : reports c p b) : ¬b ∧ ¬(c → ¬p) := by
  unfold reports at *
  grind

theorem separation (c p : Prop) : (reports c p False ∧ ¬(reports c p True)) ↔ c ∧ p := by
  unfold reports at *
  grind

end Talmud.LeatherReports
