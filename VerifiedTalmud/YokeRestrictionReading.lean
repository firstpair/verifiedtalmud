import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:5:4. Zeira rejects the proposed general-to-detail restriction to drawing a yoke because of the verse’s wording.
MODEL: Compare that proposed restriction with disqualification by work independently of yoking. Treat yoke work as sufficient on both readings.
-/
namespace Talmud.YokeRestrictionReading
open Catalog

def test (v : Person) (restrict otherWork yoke : Prop) := v=«rav-zera» ∧ (yoke ∨ ¬restrict ∧ otherWork)

theorem criterion (o y : Prop) :
    test «rav-zera» False o y ∧ ¬test «rav-zera» True o y ↔ o ∧ ¬y := by
  simp [test] at * <;> grind

theorem boundary (o y : Prop) :
    (∀ r, test «rav-zera» r o y) ↔ y := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h r
    simp [test,h]

end Talmud.YokeRestrictionReading
