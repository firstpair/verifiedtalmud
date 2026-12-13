import VerifiedTalmud.Catalog

namespace Talmud.AdditionalExclusions
open Catalog
set_option autoImplicit false

def excluded (p : Person) (b r w n : Prop) := p=«rabbi-akiva» ∧ (b ∨ r ∨ w) ∨ p=«abba-shaul» ∧ (b ∨ n)

theorem specific (b r w n : Prop) : (excluded «rabbi-akiva» b r w n ∧ ¬ excluded «abba-shaul» b r w n) ↔ ¬b ∧ (r ∨ w) ∧ ¬n := by
  have distinct : «rabbi-akiva» ≠ «abba-shaul» := by decide
  unfold excluded at *
  grind

theorem overlap (r w n : Prop) : (excluded «rabbi-akiva» False r w n ∧ excluded «abba-shaul» False r w n) ↔ n ∧ (r ∨ w) := by
  have distinct : «rabbi-akiva» ≠ «abba-shaul» := by decide
  unfold excluded at *
  grind

end Talmud.AdditionalExclusions
