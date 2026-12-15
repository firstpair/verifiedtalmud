import VerifiedTalmud.Catalog
/-! 5a:2–3. “There are those swept away without justice”: someone may die early without being judged; the flags mark being swept away and a just cause. They are added to a Torah scholar who overlooks offenses against him, as a replacement; the flags mark the scholar and his forgiving. -/
namespace Talmud.AngelOfDeathAndTheLostYears
open Catalog

def paragraph2 : List String := ["א\"ל", "רב", "ביבי", "בר", "אביי", "אית", "לכו", "רשותא", "למיעבד", "הכי", "אמר", "ליה", "ולא", "כתיב", "ויש", "נספה", "בלא", "משפט", "א\"ל", "והכתיב", "(קהלת", "א,", "ד)", "דור", "הולך", "ודור", "בא"]
def paragraph3 : List String := ["אמר", "דרעינא", "להו", "אנא", "עד", "דמלו", "להו", "לדרא", "והדר", "משלימנא", "ליה", "לדומה", "א\"ל", "סוף", "סוף", "שניה", "מאי", "עבדת", "אמר", "אי", "איכא", "צורבא", "מרבנן", "דמעביר", "במיליה", "מוסיפנא", "להו", "ליה", "והויא", "חלופיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev takenEarly (sweptAway justified : Bool) : Bool := sweptAway && !justified
abbrev receivesYears (scholar forgives : Bool) : Bool := scholar && forgives

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 1).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 14).take 4 = ["ויש", "נספה", "בלא", "משפט"]) ∧
    (takenEarly true false = true ∧ takenEarly s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 52).take 5 = ["מוסיפנא", "להו", "ליה", "והויא", "חלופיה"]) ∧
    (receivesYears true f = f ∧ receivesYears false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AngelOfDeathAndTheLostYears
