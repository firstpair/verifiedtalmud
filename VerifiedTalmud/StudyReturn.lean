import VerifiedTalmud.Catalog

namespace Talmud.StudyReturn
open Catalog
set_option autoImplicit false

def returning (p : Person) (a k r : Prop) := p=«rabbi-chiyya-b-abba» ∧ (a ∧ k → r)

theorem continued (a k r : Prop) (x : returning «rabbi-chiyya-b-abba» a k r) (h : ¬r) : (a → ¬k) ∧ (k → ¬a) := by
  unfold returning at *
  grind

theorem underdetermined (a k : Prop) : (returning «rabbi-chiyya-b-abba» a k False ∧ returning «rabbi-chiyya-b-abba» a k True) ↔ ¬a ∨ ¬k := by
  unfold returning at *
  grind

end Talmud.StudyReturn
