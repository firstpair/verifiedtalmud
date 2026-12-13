import VerifiedTalmud.Catalog

namespace Talmud.ContinuingJudgment
open Catalog
set_option autoImplicit false

def distinction (p : Person) (i c d : Prop) := p=«rav-yosef-b-chiyya» ∧ (¬i ∧ c ∧ (d → i))

theorem cessation (i c d : Prop) (x : distinction «rav-yosef-b-chiyya» i c d) : ¬d ∧ ¬(c → i) := by
  unfold distinction at *
  grind

theorem uniform (i c d a : Prop) (x : distinction «rav-yosef-b-chiyya» i c d) : ¬((c ↔ a) ∧ (d ↔ a)) := by
  unfold distinction at *
  grind

end Talmud.ContinuingJudgment
