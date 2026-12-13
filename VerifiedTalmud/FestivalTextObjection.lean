import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 78a:10-11. Rav Asi bar Natan challenges a literal separation by pointing to the Sabbath within and vows beside the festival passages.
MODEL: Test literal exclusion under narrow and broad notions of textual association. The legal interpretation continues on the next folio.
-/
namespace Talmud.FestivalTextObjection
open Catalog

def test (v : Person) (within beside broad : Prop) := v=«rabbi-yosei-b-natan» ∧ (within ∨ broad ∧ beside)

theorem criterion (w b : Prop) :
    test «rabbi-yosei-b-natan» w b True ∧ ¬test «rabbi-yosei-b-natan» w b False ↔ ¬w ∧ b := by
  simp [test] at * <;> grind

theorem boundary (w b : Prop) :
    (∀ g : Prop, test «rabbi-yosei-b-natan» w b g) ↔ w := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h g
    simp [test,h]

end Talmud.FestivalTextObjection
