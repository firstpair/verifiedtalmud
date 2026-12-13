import VerifiedTalmud.Catalog

namespace Talmud.HerbReports
open Catalog
set_option autoImplicit false

def verdict (p : Person) (a v : Prop) := (p=«rav» ∧ ¬a ∨ p=«shmuel-(amora)» ∧ a) ∧ v

theorem opposed (a b v : Prop) (x : verdict «rav» a v) (y : verdict «shmuel-(amora)» b v) : ¬(a ↔ b) ∧ v := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold verdict at *
  grind

theorem inference (v : Prop) (x : v) : verdict «rav» False v ∧ verdict «shmuel-(amora)» True v ∧ ¬verdict «rav» True v := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold verdict at *
  grind

end Talmud.HerbReports
