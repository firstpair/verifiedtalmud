import VerifiedTalmud.Catalog

namespace Talmud.CommonDonee
open Catalog
set_option autoImplicit false

def accepts (p : Person) (c t : Prop) := (p=«rabbi-akiva» ∧ (c ↔ t)) ∨ (p=«rabbi-elazar-b-azaryah» ∧ (t → c))

theorem safe (p : Person) (c : Prop) : accepts p c True ∧ accepts p c False ↔ p=«rabbi-elazar-b-azaryah» ∧ c := by
  have distinct : «rabbi-akiva» ≠ «rabbi-elazar-b-azaryah» := by decide
  unfold accepts at *
  grind

theorem difference (c t : Prop) : accepts «rabbi-elazar-b-azaryah» c t ∧ ¬accepts «rabbi-akiva» c t ↔ c ∧ ¬t := by
  have distinct : «rabbi-akiva» ≠ «rabbi-elazar-b-azaryah» := by decide
  unfold accepts at *
  grind

end Talmud.CommonDonee
