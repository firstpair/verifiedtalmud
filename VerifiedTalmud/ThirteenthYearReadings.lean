import VerifiedTalmud.Catalog

namespace Talmud.ThirteenthYearReadings
open Catalog
set_option autoImplicit false

def after (p : Person) (g a : Prop) := (p=«rabi» ∧ (a ↔ g) ∨ p=«rabbi-shimon-b-elazar» ∧ (a ↔ ¬g))

theorem sameChild (g a b : Prop) (h : after «rabi» g a) (k : after «rabbi-shimon-b-elazar» g b) : (a ↔ ¬b) := by
  have distinct : «rabi» ≠ «rabbi-shimon-b-elazar» := by decide
  unfold after at *
  grind

theorem different (g a b : Prop) (h : after «rabi» g a) (k : after «rabbi-shimon-b-elazar» (¬g) b) : (a ↔ b) := by
  have distinct : «rabi» ≠ «rabbi-shimon-b-elazar» := by decide
  unfold after at *
  grind

end Talmud.ThirteenthYearReadings
