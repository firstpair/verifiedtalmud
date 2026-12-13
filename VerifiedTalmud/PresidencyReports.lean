import VerifiedTalmud.Catalog

namespace Talmud.PresidencyReports
open Catalog
set_option autoImplicit false

def president (p : Person) (a x : Prop) := (p=«yehudah-b-tabbai» ∧ a) ∨ (p=«shimon-b-shetach» ∧ x)

theorem split (a x : Prop) : (president «yehudah-b-tabbai» a x ∧ ¬president «shimon-b-shetach» a x) ↔ a ∧ ¬x := by
  have distinct : «yehudah-b-tabbai» ≠ «shimon-b-shetach» := by decide
  unfold president at *
  grind

theorem rival : president «yehudah-b-tabbai» True True ∧ president «shimon-b-shetach» True True := by
  have distinct : «yehudah-b-tabbai» ≠ «shimon-b-shetach» := by decide
  unfold president at *
  grind

end Talmud.PresidencyReports
