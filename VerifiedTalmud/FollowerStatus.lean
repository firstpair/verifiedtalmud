import VerifiedTalmud.Catalog

namespace Talmud.FollowerStatus
open Catalog
set_option autoImplicit false

def student (p : Person) (m s : Prop) := p=«rav» ∧ ((m → s) ∧ (¬m → s))

theorem invariant (m s : Prop) (h : student «rav» m s) : student «rav» (¬m) s ∧ ¬student «rav» m (¬s) := by
  unfold student at *
  by_cases m <;> grind

theorem noGain (m s n t : Prop) (h : student «rav» m s) (k : student «rav» n t) : (s ↔ t) ∧ ¬(s ∧ ¬t) ∧ ¬(t ∧ ¬s) := by
  unfold student at *
  grind

end Talmud.FollowerStatus
