import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 30a:3. Rabbah and Yosef distinguish diluted wine for exposure from cooked wine for libation. Jacob bar Idi adds cooked wine for exposure.
MODEL: Track express grounds of exemption alone. Silence is not prohibition or a safety judgment.
-/
namespace Talmud.TwoWineQuestions
open Catalog

def test (v : Person) (colleague : Person) (newReport exposure diluted cooked : Prop) := v=«rabbah-b-nachmani» ∧ colleague=«rav-yosef-b-chiyya» ∧ (exposure ∧ (diluted ∨ newReport ∧ cooked) ∨ ¬exposure ∧ cooked)

theorem criterion (e d c : Prop) :
    test «rabbah-b-nachmani» «rav-yosef-b-chiyya» True e d c ∧ ¬test «rabbah-b-nachmani» «rav-yosef-b-chiyya» False e d c ↔ e ∧ ¬d ∧ c := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (d c : Prop) :
    (∀ e : Prop, test «rabbah-b-nachmani» «rav-yosef-b-chiyya» True e d c) ↔ c := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h e
    simp [test,h] <;> grind

end Talmud.TwoWineQuestions
