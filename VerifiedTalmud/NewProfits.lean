import VerifiedTalmud.Catalog

namespace Talmud.NewProfits
open Catalog
set_option autoImplicit false

def windfall (p : Person) (b f : Prop) := p=«rava» ∧ b ∨ p=«rav-pappa» ∧ f

theorem separate (b f : Prop) : (¬(windfall «rava» b f ↔ windfall «rav-pappa» b f)) ↔ b ∧ ¬f ∨ f ∧ ¬b := by
  have distinct : «rava» ≠ «rav-pappa» := by decide
  unfold windfall at *
  grind

theorem joint (b f : Prop) : (¬windfall «rava» b f ∧ ¬windfall «rav-pappa» b f) ↔ ¬(b ∨ f) := by
  have distinct : «rava» ≠ «rav-pappa» := by decide
  unfold windfall at *
  grind

end Talmud.NewProfits
