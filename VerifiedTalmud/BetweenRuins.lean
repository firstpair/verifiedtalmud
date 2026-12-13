import VerifiedTalmud.Catalog

namespace Talmud.BetweenRuins
open Catalog
set_option autoImplicit false

def useRuin (p : Person) (e v : Prop) := p=«rav-huna» ∧ ¬e ∨ p=«rav-hiyya-b-rav» ∧ v

theorem distinguish (e v : Prop) : (useRuin «rav-huna» e v ↔ useRuin «rav-hiyya-b-rav» e v) ↔ (v ↔ ¬e) := by
  have distinct : «rav-huna» ≠ «rav-hiyya-b-rav» := by decide
  unfold useRuin at *
  grind

theorem asym (p : Person) (v : Prop) : useRuin p False v ∧ ¬useRuin p True v ↔ p=«rav-huna» := by
  have distinct : «rav-huna» ≠ «rav-hiyya-b-rav» := by decide
  unfold useRuin at *
  grind

end Talmud.BetweenRuins
