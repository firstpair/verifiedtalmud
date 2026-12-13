import VerifiedTalmud.Catalog

namespace Talmud.FishAndEgg
open Catalog
set_option autoImplicit false

def accepted (reporter : Person) (shammai mixed : Prop) :=
  reporter = «rava» ∨ (reporter = «rabbi-shimon-b-elazar» ∧ (¬shammai ∨ mixed))

theorem oneDish (s m : Prop) :
    accepted «rava» s m ∧ ¬accepted «rabbi-shimon-b-elazar» s m ↔ s ∧ ¬m := by
  have distinct : «rava» ≠ «rabbi-shimon-b-elazar» := by decide
  unfold accepted at *
  grind

theorem inconclusive (m : Prop) :
    (accepted «rava» False m ↔ accepted «rabbi-shimon-b-elazar» False m) := by
  have distinct : «rava» ≠ «rabbi-shimon-b-elazar» := by decide
  unfold accepted at *
  grind

end Talmud.FishAndEgg
