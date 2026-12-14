import VerifiedTalmud.Catalog
/-! 30b:9–10. The maidservant’s debt diminishes over time, while interest keeps growing. Not to you but to a stranger, a resident alien and not a convert. No sage is named in these paragraphs. -/
namespace Talmud.SellingHisDaughterBeforeInterest
open Catalog

def paragraph9 : List String := ["לא", "באת", "לידו", "עד", "שמוכר", "את", "בתו", "שנאמר", "(שמות", "כא,", "ז)", "וכי", "ימכור", "איש", "[את]", "בתו", "לאמה", "ואע\"ג", "דבתו", "בהאי", "ענינא", "ליתא", "ניחא", "לאיניש", "דליזבין", "ברתיה", "ולא", "ליזיף", "בריביתא", "דאילו", "התם", "מיגרעא", "ואזלא", "ואילו", "הכא", "קא", "מוספא", "ואזלא"]
def paragraph10 : List String := ["לא", "באת", "לידו", "לסוף", "שמוכר", "את", "עצמו", "שנאמר", "(ויקרא", "כה,", "לט)", "כי", "ימוך", "אחיך", "עמך", "ונמכר", "לך", "לא", "לך", "אלא", "לגר", "שנאמר", "לגר", "ולא", "לגר", "צדק", "אלא", "לגר", "תושב", "שנאמר", "לגר", "תושב"]

def words : List String := paragraph9 ++ paragraph10
abbrev prefersSale (saleDiminishes interestGrows : Bool) := saleDiminishes && interestGrows
abbrev soldToResidentAlien (notToYou toResident : Bool) := notToYou && toResident

theorem textualCase (i : Bool) :
    ((words.drop 29).take 9 = ["דאילו", "התם", "מיגרעא", "ואזלא", "ואילו", "הכא", "קא", "מוספא", "ואזלא"]) ∧
    (prefersSale true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r : Bool) :
    ((words.drop 55).take 4 = ["לא", "לך", "אלא", "לגר"]) ∧
    (soldToResidentAlien true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SellingHisDaughterBeforeInterest
