import VerifiedTalmud.Catalog

namespace Talmud.DebtBetrothal
open Catalog
set_option autoImplicit false

def reading (p : Person) (d m r : Prop) := p=«rav-pappa» ∧ (m ∧ (d → ¬r))

theorem contrast (d m r : Prop) (h : reading «rav-pappa» d m r) (x : d) : m ∧ ¬r ∧ ¬(m ↔ r) := by
  unfold reading at *
  grind

theorem notUnique : reading «rav-pappa» True True False ∧ reading «rav-pappa» False True False := by
  unfold reading at *
  grind

end Talmud.DebtBetrothal
