import VerifiedTalmud.Catalog

namespace Talmud.LooseReeds
open Catalog
set_option autoImplicit false

def majority (p : Person) (b g : Prop) := (p=«rav-huna» ∧ b ∧ ¬g) ∨ (p=«rav-chisda» ∧ ¬b ∧ ¬g)

theorem opposite (b g : Prop) : (majority «rav-huna» b g ∨ majority «rav-chisda» b g) ↔ ¬g := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold majority at *
  grind

theorem reverse (b g : Prop) : (majority «rav-huna» b g ↔ majority «rav-chisda» (¬b) g) ∧ ¬(majority «rav-huna» b g ∧ majority «rav-chisda» b g) := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold majority at *
  grind

end Talmud.LooseReeds
