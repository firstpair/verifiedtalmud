import VerifiedTalmud.Catalog
/-! 113b:11–12. Take one hundred and twenty as the barrels received and one hundred as the number paid for. A true flag marks an owner who accepts payment for the grapes, as the reply says of the gentile owner. -/
namespace Talmud.BarrelsAndGrapes
open Catalog

def paragraph11 : List String := ["רב", "כהנא", "זבן", "מכותי", "מאה", "ועשרים", "חביתא", "במאה", "ואבלע", "ליה", "חד", "זוזא", "אמר", "ליה", "חזי", "דעלך", "קא", "סמיכנא", "רבינא", "זבן", "דיקלא", "הוא", "וכותי", "לצלחא", "א\"ל", "לשמעיה", "קדם", "ואייתי", "מעיקרו", "דכותי", "מניינא", "ידע"]
def paragraph12 : List String := ["רב", "אשי", "הוה", "קאזיל", "באורחא", "חזא", "שיבשא", "דגופנא", "בפרדיסא", "ותלי", "בה", "קיטופי", "דעינבי", "אמר", "ליה", "לשמעיה", "זיל", "חזי", "אי", "דכותי", "נינהו", "אייתי", "אי", "דישראל", "נינהו", "לא", "אייתי", "לי", "שמע", "ההוא", "כותי", "דהוה", "יתיב", "בפרדיסא", "אמר", "ליה", "דכותי", "שרי", "א\"ל", "כותי", "שקיל", "דמי", "ישראל", "לא", "שקיל", "דמי"]

def words : List String := paragraph11 ++ paragraph12
abbrev takesPayment (gentile : Bool) := gentile

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 33).take 1 = ["אשי"]) else
  false

theorem textualCase (r p : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 4 = ["מאה", "ועשרים", "חביתא", "במאה"]) ∧
    (r = 120 → p = 100 → r - p = 20) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 72).take 6 = ["שקיל", "דמי", "ישראל", "לא", "שקיל", "דמי"]) ∧
    (takesPayment a ≠ takesPayment b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BarrelsAndGrapes
