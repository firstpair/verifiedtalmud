import VerifiedTalmud.Catalog

namespace Talmud.WheatSoakingCaution
open Catalog
set_option autoImplicit false

def avoid (p : Person) (b s a : Prop) := (a ↔ b ∨ (p=«rabbah-b-nachmani» ∧ s) ∨ p=«rava»)

theorem separate (b s : Prop) : (avoid «rava» b s True ∧ avoid «rabbah-b-nachmani» b s False ↔ ¬b ∧ ¬s) := by
  have distinct : «rabbah-b-nachmani» ≠ «rava» := by decide
  unfold avoid at *
  grind

theorem cannotInfer (b s : Prop) : (avoid «rabbah-b-nachmani» b s True ↔ avoid «rava» b s True) ↔ b ∨ s := by
  have distinct : «rabbah-b-nachmani» ≠ «rava» := by decide
  unfold avoid at *
  grind

end Talmud.WheatSoakingCaution
