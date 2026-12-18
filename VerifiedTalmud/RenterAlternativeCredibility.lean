import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 36a:9-11. Rava credits the available alternative plea while Abaye objects in the face of contrary witnesses.
MODEL: Model only the force of this argument. The ability to make the alternative plea is necessary, and conclusive contrary evidence defeats it on the objection, unlike mere suspicion.
-/
namespace Talmud.RenterAlternativeCredibility
open Catalog

def test (v : Person) (p e : Prop) := p ∧ (v=«rava» ∨ v=«abaye» ∧ ¬e)

def attribution9 : List String := ["מתקיף", "לה", "מר", "בר", "רב", "אשי", "מאי", "שנא", "מההוא", "גברא", "דאוגר", "ליה", "חמרא", "לחבריה", "וא\"ל", "לא", "תיזיל", "באורחא", "דנהר", "פקוד", "דאיכא", "מיא", "זיל", "באורחא", "דנרש", "דליכא", "מיא", "אזל", "באורחא", "דנהר", "פקוד", "ומית", "חמרא", "ואתא", "וא\"ל", "באורחא", "דנהר", "פקוד", "אזלי", "ומיהו", "מיא", "לא", "הוו"]
def attribution11 : List String := ["הכי", "השתא", "התם", "ודאי", "איכא", "מיא", "התם", "ודאי", "שדי", "ביה", "מומא", "חששא", "הוא", "ובמקום", "חששא", "אמרינן", "מה", "לו", "לשקר", "יתיב", "רבינא", "וקאמר", "להאי", "שמעתא", "בלא", "גברא", "א\"ל", "רבא", "זוטי", "לרבינא", "אנן", "משמיה", "דר'", "אילעא", "מתנינן", "לה"]

def participant (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((attribution9.drop 2).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «ravina-unspecified» then decide ((attribution11.drop 19).take 2 = ["יתיב", "רבינא"]) else
  if p = «rava-zuti» then decide ((attribution11.drop 27).take 2 = ["רבא", "זוטי"]) else
  if p = «rabbi-ilaa» then decide ((attribution11.drop 33).take 1 = ["אילעא"]) else
  false

theorem criterion (p e : Prop) :
    (participant «mar-b-rav-ashi» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rava-zuti» = true ∧
     participant «rabbi-ilaa» = true) ∧
    ((test «rava» p e ↔ test «abaye» p e) ↔ (p → ¬e)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (p e : Prop) (q : test «rava» p e) :
    (participant «mar-b-rav-ashi» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rava-zuti» = true ∧
     participant «rabbi-ilaa» = true) ∧
    (¬test «abaye» p e ↔ test «abaye» p (¬e)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.RenterAlternativeCredibility
