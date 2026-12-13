import VerifiedTalmud.Catalog

namespace Talmud.ShadeStandards
open Catalog
set_option autoImplicit false

def classification (p : Person) (b l : Prop) := p=«shmuel-(amora)» ∧ b ∨ p=«rabbi-elazar-b-pedat» ∧ l

theorem identify (b l : Prop) (a : ¬(b ∧ l)) : ¬(classification «shmuel-(amora)» b l ∧ classification «rabbi-elazar-b-pedat» b l) ∧ (classification «shmuel-(amora)» b l → ¬l) := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold classification at *
  grind

theorem unlisted (b l : Prop) : ¬classification «shmuel-(amora)» b l ∧ ¬classification «rabbi-elazar-b-pedat» b l ↔ ¬b ∧ ¬l := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold classification at *
  grind

end Talmud.ShadeStandards
