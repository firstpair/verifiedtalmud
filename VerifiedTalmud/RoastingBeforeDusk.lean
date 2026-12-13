import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:11:3. The reason transmitted in Rabbi Zeira’s name is invalidity. Rabbi Yose explains that neither eating underdone meat nor finishing the roast on the Sabbath is available.
MODEL: Test the two proposed routes alone, with a counterfactual permission to finish and a separate possibility of eating underdone meat. Leave the final reheating question open.
-/
namespace Talmud.RoastingBeforeDusk
open Catalog

def test (v : Person) (done finish raw : Prop) := v=«rav-zera» ∧ (done ∨ finish ∨ raw)

theorem criterion (d f r : Prop) :
    test «rav-zera» d True r ∧ ¬test «rav-zera» d f r ↔ ¬d ∧ ¬f ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (f r : Prop) :
    (∀ d : Prop, test «rav-zera» d f r → d) ↔ ¬f ∧ ¬r := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h d
    simp [test] <;> grind

end Talmud.RoastingBeforeDusk
