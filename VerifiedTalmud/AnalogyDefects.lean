import VerifiedTalmud.Catalog

namespace Talmud.AnalogyDefects
open Catalog
set_option autoImplicit false

def obstacle (p : Person) (d b f : Prop) := d ∨ b ∨ (p=«rav-chisda» ∧ f)

theorem shared (d b f : Prop) (h : obstacle «rabbi-shimon-b-lakish» d b f) : obstacle «rav-chisda» d b False ∧ obstacle «rabbi-shimon-b-lakish» d b False := by
  have distinct : «rav-chisda» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold obstacle at *
  grind

theorem extra (d b f : Prop) : (obstacle «rav-chisda» d b f ∧ ¬obstacle «rabbi-shimon-b-lakish» d b f) ↔ f ∧ ¬d ∧ ¬b := by
  have distinct : «rav-chisda» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold obstacle at *
  grind

end Talmud.AnalogyDefects
