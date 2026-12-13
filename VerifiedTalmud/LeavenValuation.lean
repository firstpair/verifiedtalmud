import VerifiedTalmud.Catalog

namespace Talmud.LeavenValuation
open Catalog
set_option autoImplicit false

def positive (p : Person) (v q : Nat) := p=«rabbi-akiva» ∧ 0<v ∨ p=«rabbi-yohanan-b-nuri» ∧ 0<q

theorem gap (v q : Nat) : positive «rabbi-yohanan-b-nuri» v q ∧ ¬positive «rabbi-akiva» v q ↔ v=0 ∧ 0<q := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold positive at *
  grind

theorem agreement (v q : Nat) : (positive «rabbi-akiva» v q ↔ positive «rabbi-yohanan-b-nuri» v q) ↔ (v=0 ↔ q=0) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold positive at *
  grind

end Talmud.LeavenValuation
