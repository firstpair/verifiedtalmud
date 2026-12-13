import VerifiedTalmud.Catalog

namespace Talmud.BakingAnalogy
open Catalog
set_option autoImplicit false

def matchBread (p : Person) (v k d h o : Prop) := p=«rav-yosef-b-chiyya» ∧ (v ∧ k ∧ d ∧ h ∧ o)

theorem oven (v k d h : Prop) : (matchBread «rav-yosef-b-chiyya» v k d h True ∧ ¬ matchBread «rav-yosef-b-chiyya» v k d h False) ↔ v ∧ k ∧ d ∧ h := by
  unfold matchBread at *
  grind

theorem twoChanges (v k d h o : Prop) (x : ¬ matchBread «rav-yosef-b-chiyya» True True d h o) (y : ¬ matchBread «rav-yosef-b-chiyya» v k True True True) : ¬ matchBread «rav-yosef-b-chiyya» v k d h o ∧ (¬v ∨ ¬k) ∧ (¬d ∨ ¬h ∨ ¬o) := by
  unfold matchBread at *
  grind

end Talmud.BakingAnalogy
