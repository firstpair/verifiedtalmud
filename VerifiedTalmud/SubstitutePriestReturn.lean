import VerifiedTalmud.Catalog

namespace Talmud.SubstitutePriestReturn
open Catalog
set_option autoImplicit false

def position (p : Person) (r d : Prop) := r ∧ ((p=«rabbi-meir» ∧ d) ∨ (p=«rabbi-yose-b-chalafta» ∧ ¬d))

theorem agreement (r d t : Prop) (h : position «rabbi-meir» r d) (k : position «rabbi-yose-b-chalafta» r t) : r ∧ d≠t := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold position at *
  grind

theorem identify (r d : Prop) (h : position «rabbi-meir» r d ∨ position «rabbi-yose-b-chalafta» r d) : (position «rabbi-meir» r d ↔ d) ∧ (position «rabbi-yose-b-chalafta» r d ↔ ¬d) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold position at *
  grind

end Talmud.SubstitutePriestReturn
