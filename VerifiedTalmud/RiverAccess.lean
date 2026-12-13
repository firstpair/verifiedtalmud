import VerifiedTalmud.Catalog

namespace Talmud.RiverAccess
open Catalog
set_option autoImplicit false

/- Passage requires both the local stretch and the remainder to be clear. -/
def improvement (visitor owner : Person) (localClear restClear : Prop) :=
  visitor = «rebbi-abba-b-rav-nahman» ∧ owner = «rabbah-b-rav-huna» ∧
  ¬(localClear ∧ restClear) ∧ (True ∧ restClear)

theorem criterion (a b : Prop) :
    improvement «rebbi-abba-b-rav-nahman» «rabbah-b-rav-huna» a b ↔ ¬a ∧ b := by
  unfold improvement
  grind

theorem local_insufficient :
    ¬∃ judge : Prop → Prop, ∀ a b,
    judge a ↔ improvement «rebbi-abba-b-rav-nahman» «rabbah-b-rav-huna» a b := by
  rintro ⟨f,h⟩
  have x := h False True
  have y := h False False
  simp [criterion] at x y
  contradiction

end Talmud.RiverAccess
