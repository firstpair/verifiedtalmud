import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 57b:19. Rav Pappa restricts the adverse interpretation of a removal in the dream to footwear.
MODEL: In the adjoining contrast use flags for removal versus gift, footwear, and dust or mustard. Model only the stated symbolic classification, without forecasting events.
-/
namespace Talmud.FootwearDreamReading
open Catalog

def test (v : Person) (r f d : Prop) := v=«rav-pappa» ∧ ((r ∧ f ∨ ¬r ∧ d))

theorem criterion (f d : Prop) :
    (test «rav-pappa» True f d ↔ test «rav-pappa» False f d) ↔ (f ↔ d) := by
  simp [test] at * <;> grind

theorem boundary (r f d : Prop) :
    ¬test «rav-pappa» r f d ∧ ¬test «rav-pappa» (¬r) f d ↔ ¬f ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.FootwearDreamReading
