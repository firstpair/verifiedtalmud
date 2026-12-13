import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 6:3:5. Rabbi affirms the elder’s conclusion against Rav’s first response but supplies the singular wording.
MODEL: Contrast the singular requirement with testing whether any of the pair is neither hidden nor suspended. Fix the upper and lower positions as discussed.
-/
namespace Talmud.SuperposedExclusions
open Catalog

def test (v w : Person) (s h f : Prop) := v=«rav» ∧ w=«rabi» ∧ (¬s ∧ (¬h ∨ ¬f))

theorem criterion (h f : Prop) :
    ¬test «rav» «rabi» False h f ∧ ¬test «rav» «rabi» True h f ↔ h ∧ f := by
  simp [test,«rav»,«rabi»] at * <;> grind

theorem boundary (h f : Prop) :
    test «rav» «rabi» False h f ∧ ¬test «rav» «rabi» True h f ↔ ¬h ∨ ¬f := by
  simp [test,«rav»,«rabi»] at * <;> grind

end Talmud.SuperposedExclusions
