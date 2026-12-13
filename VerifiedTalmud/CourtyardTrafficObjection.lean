import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 8a:16-18. Rav Bivi bar Abaye explains why the breached courtyards alone need not prove Rav’s alley ruling.
MODEL: Let x add Rav’s observation to a rule derived for no public traffic, t record traffic and c and a permission for the larger courtyard and smaller side. Hold the smaller side forbidden.
-/
namespace Talmud.CourtyardTrafficObjection
open Catalog

def test (v w : Person) (x t c a : Prop) := v=«rav-bivi-b-abaye» ∧ w=«rav» ∧ (¬a ∧ (¬t ∨ x → c))

theorem criterion (t c a : Prop) :
    test «rav-bivi-b-abaye» «rav» False t c a ∧ ¬test «rav-bivi-b-abaye» «rav» True t c a ↔ t ∧ ¬c ∧ ¬a := by
  simp [test,«rav-bivi-b-abaye»,«rav»] at * <;> grind

theorem boundary (x t : Prop) :
    (test «rav-bivi-b-abaye» «rav» x t True False ∧ test «rav-bivi-b-abaye» «rav» x t False False) ↔ t ∧ ¬x := by
  simp [test,«rav-bivi-b-abaye»,«rav»] at * <;> grind

end Talmud.CourtyardTrafficObjection
