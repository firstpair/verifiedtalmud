import VerifiedTalmud.Catalog

namespace Talmud.NutInference
open Catalog
set_option autoImplicit false

def explains (p : Person) (s l : Prop) := p=«rav» ∧ (s ∨ l)

theorem underdetermined (s : Prop) : explains «rav» s True ∧ explains «rav» (¬s) True := by
  unfold explains at *
  grind

theorem identify (s l : Prop) (h : explains «rav» s l) : (¬explains «rav» (¬s) l ↔ ¬l) := by
  unfold explains at *
  grind

end Talmud.NutInference
