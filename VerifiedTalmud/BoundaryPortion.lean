import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 84b:8-9. Rav Pappa distinguishes overall fitness from edibility of a particular portion and cites Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka.
MODEL: Compare the overall test in Rav Pappa’s explanation with the local test in the cited baraita. Do not assign him a personal verdict.
-/
namespace Talmud.BoundaryPortion
open Catalog

def test (v : Person) (whole portion : Prop) := whole ∧ (v=«rav-pappa» ∨ portion)

def attribution9 : List String := ["כדתניא", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "אבר", "שיצא", "מקצתו", "ושברו", "אין", "בו", "משום", "שבירת", "העצם"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((attribution9.drop 6).take 3 = ["יוחנן", "בן", "ברוקה"]) else
  false

theorem dispute (w p : Prop) :
    (participant «rabbi-yohanan-b-berokah» = true) ∧
    (test «rav-pappa» w p ∧ ¬test «rabbi-yishmael-b-yohanan-b-berokah» w p ↔ w ∧ ¬p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rabbi-yishmael-b-yohanan-b-berokah»] at * <;> grind

theorem recover (w : Prop) :
    (participant «rabbi-yohanan-b-berokah» = true) ∧
    ((test «rabbi-yishmael-b-yohanan-b-berokah» w True ↔ test «rabbi-yishmael-b-yohanan-b-berokah» w False) ↔ ¬w) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rabbi-yishmael-b-yohanan-b-berokah»] at * <;> grind

end Talmud.BoundaryPortion
