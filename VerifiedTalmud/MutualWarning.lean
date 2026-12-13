import VerifiedTalmud.Catalog

namespace Talmud.MutualWarning
open Catalog
set_option autoImplicit false

def partners (p : Person) (a b : Prop) := p=«rava» ∧ (a → b) ∧ (¬a → ¬b)

theorem contrast (a b c d : Prop) (x : partners «rava» a b) (y : partners «rava» c d) : (a ↔ c) ↔ (b ↔ d) := by
  unfold partners at *
  grind

theorem counter (a b : Prop) (x : partners «rava» a b) : partners «rava» (¬a) (¬b) ∧ ¬partners «rava» (¬a) b := by
  unfold partners at *
  by_cases a <;> grind

end Talmud.MutualWarning
