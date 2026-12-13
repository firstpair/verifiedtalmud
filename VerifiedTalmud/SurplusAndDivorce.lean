import VerifiedTalmud.Catalog

namespace Talmud.SurplusAndDivorce
open Catalog
set_option autoImplicit false

def concern (p : Person) (e o : Nat) (d : Prop) := (p=«rabbi-akiva» ∧ o<e) ∨ (p=«rabbi-yohanan-b-nuri» ∧ d)

theorem excess (e o : Nat) (d : Prop) : (concern «rabbi-akiva» e o d ∧ ¬ concern «rabbi-yohanan-b-nuri» e o d) ↔ 0<e-o ∧ ¬d := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold concern at *
  grind

theorem other (e o : Nat) (d : Prop) : (concern «rabbi-yohanan-b-nuri» e o d ∧ ¬ concern «rabbi-akiva» e o d) ↔ d ∧ e≤o := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold concern at *
  grind

end Talmud.SurplusAndDivorce
