import VerifiedTalmud.Catalog
/-! 171a:5–7. Take the debt and the payment in dinars. Rabbi Yosei counts one disagreement on the first reading and two on the second. -/
namespace Talmud.HalfPaidThousand
open Catalog

def paragraph5 : List String := ["מאי", "ברייתא", "דתניא", "הרי", "שהיו", "נושין", "בו", "אלף", "זוז", "ופרע", "מהן", "חמש", "מאות", "זוז", "עדים", "מקרעין", "את", "השטר", "וכותבין", "לו", "שטר", "אחר", "מזמן", "ראשון", "דברי", "רבי", "יהודה", "רבי", "יוסי", "אומר", "שטר", "זה", "יהא", "מונח", "במקומו", "ויכתבו", "שובר"]
def paragraph6 : List String := ["ומפני", "שני", "דברים", "אמרו", "כותבין", "שובר", "אחת", "כדי", "שיכוף", "לפורעו", "ואחת", "כדי", "שיגבה", "מזמן", "ראשון"]
def paragraph7 : List String := ["והא", "רבי", "יהודה", "נמי", "מזמן", "ראשון", "קאמר", "הכי", "קאמר", "ליה", "ר'", "יוסי", "לרבי", "יהודה", "אי", "מזמן", "ראשון", "קאמרת", "פליגנא", "עלך", "בחדא", "אי", "מזמן", "שני", "קאמרת", "פליגנא", "עלך", "בתרתי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (debt paid : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 9 = ["נושין", "בו", "אלף", "זוז", "ופרע", "מהן", "חמש", "מאות", "זוז"]) ∧
    (debt = 1000 → paid = 500 → debt - paid = 500) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (one two : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 70).take 3 = ["פליגנא", "עלך", "בחדא"] ∧
     (words.drop 77).take 3 = ["פליגנא", "עלך", "בתרתי"]) ∧
    (one = 1 → two = 2 → two - one = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfPaidThousand
