import VerifiedTalmud.Catalog
/-! 75b:10. Count presumptions as grouped in the reply. Inspection supports acceptance in either case. Bodily status contributes a second reason only while the evidence fails to establish an earlier condition. Following the continuation, reluctance to accept remains on the other side and possession of the money joins it in the earlier case. This two-against-one comparison describes this argument alone. -/
namespace Talmud.AConflictOfPresumptions
open Catalog

def words : List String := ["אלא", "משנתארסה", "משום", "דאיכא", "תרתי", "חזקה", "העמד", "הגוף", "על", "חזקתו", "וחזקה", "אין", "אדם", "שותה", "בכוס", "אא\"כ", "בודקו", "והאי", "ראה", "וניפייס", "הוא", "מאי", "אמרת", "חזקה", "אין", "אדם", "מיפייס", "במומין", "הוי"]
def context75bp6 : List String := ["רבא", "אמר", "רישא", "כאן", "נמצאו", "וכאן", "היו", "סיפא", "נמי", "כאן", "נמצאו", "וכאן", "היו"]
def context75bp7 : List String := ["איתיביה", "אביי", "נכנסה", "לרשות", "הבעל", "הבעל", "צריך", "להביא", "ראיה", "שעד", "שלא", "תתארס", "היו", "בה", "מומין", "אלו", "והיה", "מקחו", "מקח", "טעות", "עד", "שלא", "תתארס", "אין", "משתתארס", "לא", "ואמאי", "לימא", "כאן", "נמצאו", "וכאן", "היו"]
def context76ap1 : List String := ["חדא", "במקום", "תרתי", "וחדא", "במקום", "תרתי", "לא", "אמרינן", "עד", "שלא", "תתארס", "העמד", "הגוף", "על", "חזקתו", "לא", "איכא", "למימר", "מאי", "איכא", "חזקה", "דאין", "אדם", "שותה", "בכוס", "אלא", "אם", "כן", "בודקו", "והאי", "ראה", "וניפייס", "הוא", "אדרבה", "חזקה", "אין", "אדם", "מיפייס", "במומין", "והעמד", "ממון", "על", "חזקתו"]


def support (before : Bool) : Nat := 1 + (!before).toNat
def oppose (before : Bool) : Nat := 1 + before.toNat

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context75bp6.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «abaye» then decide ((context75bp7.drop 0).take 2 = ["איתיביה", "אביי"]) else
  false

theorem acceptance (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 4 = ["משנתארסה", "משום", "דאיכא", "תרתי"] ∧
     (words.drop 6).take 4 = ["העמד", "הגוף", "על", "חזקתו"] ∧
     (words.drop 10).take 7 = ["וחזקה", "אין", "אדם", "שותה", "בכוס", "אא\"כ", "בודקו"]) ∧
    (support b = 2 ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem reversal (b : Bool) :
    (inPassage «rava» = true ∧
     (context76ap1.drop 0).take 8 = ["חדא", "במקום", "תרתי", "וחדא", "במקום", "תרתי", "לא", "אמרינן"] ∧
     (context76ap1.drop 39).take 4 = ["והעמד", "ממון", "על", "חזקתו"] ∧
     (words.drop 21).take 8 = ["מאי", "אמרת", "חזקה", "אין", "אדם", "מיפייס", "במומין", "הוי"]) ∧
    (support b + oppose b = 3 ∧ (support b < oppose b ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AConflictOfPresumptions
