import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67b:12–13. An animal needs slaughter, and slaughter does nothing for the worms within it. Ravina, to whom he speaks, is not identified among his namesakes. Fish are permitted by mere gathering, so the first flag is false for them. -/
namespace Talmud.WormsInFishAndInAnimals
open Catalog

def paragraph12 : List String := ["אמר", "לה", "רבינא", "לאימיה", "אבלע", "לי", "ואנא", "איכול", "א\"ל", "רב", "משרשיא", "בריה", "דרב", "אחא", "לרבינא", "מאי", "שנא", "מהא", "דתניא", "(ויקרא", "יא,", "יא)", "ואת", "נבלתם", "תשקצו", "לרבות", "את", "הדרנים", "שבבהמה"]
def paragraph13 : List String := ["א\"ל", "הכי", "השתא", "בהמה", "בשחיטה", "הוא", "דמשתריא", "והני", "מדלא", "קא", "מהניא", "להו", "שחיטה", "באיסורייהו", "קיימן", "אבל", "דגים", "באסיפה", "בעלמא", "מישתרי", "והני", "כי", "קא", "גבלן", "בהיתרא", "קא", "גבלן"]

def words : List String := paragraph12 ++ paragraph13
abbrev wormsPermitted (hostNeedsSlaughter slaughterPermitsWorms : Bool) := !hostNeedsSlaughter || slaughterPermitsWorms

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya-b-rav-aha» then decide ((words.drop 10).take 4 = ["משרשיא", "בריה", "דרב", "אחא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-mesharshiya-b-rav-aha» = true ∧
     (words.drop 25).take 4 = ["לרבות", "את", "הדרנים", "שבבהמה"]) ∧
    (wormsPermitted true false = false ∧ (wormsPermitted true h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-mesharshiya-b-rav-aha» = true ∧
     (words.drop 44).take 5 = ["אבל", "דגים", "באסיפה", "בעלמא", "מישתרי"]) ∧
    (wormsPermitted false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WormsInFishAndInAnimals
