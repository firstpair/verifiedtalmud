import VerifiedTalmud.Catalog
/-! 28b:9–10. Take the day as twelve hours. The second flag marks the verse as extending the duty to the present time. -/
namespace Talmud.LeavenFromSixHours
open Catalog

def paragraph9 : List String := ["אמר", "מר", "ומנין", "לאוכל", "חמץ", "משש", "שעות", "ולמעלה", "שהוא", "עובר", "בלא", "תעשה", "שנאמר", "לא", "תאכל", "עליו", "חמץ", "דברי", "רבי", "יהודה", "אמר", "לו", "ר'", "שמעון", "וכי", "אפשר", "לומר", "כן", "והלא", "כבר", "נאמר", "לא", "תאכל", "עליו", "חמץ", "שבעת", "ימים", "תאכל", "עליו", "מצות"]
def paragraph10 : List String := ["ורבי", "יהודה", "שפיר", "קאמר", "ליה", "רבי", "שמעון", "ורבי", "יהודה", "אמר", "לך", "ההוא", "לקובעו", "חובה", "אפילו", "בזמן", "הזה", "הוא", "דאתא"]

def words : List String := paragraph9 ++ paragraph10
abbrev obligation (paschalOffered verseExtends : Bool) := paschalOffered || verseExtends

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 1 = ["שמעון"]) else
  false

theorem textualCase (start day : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 3 = ["משש", "שעות", "ולמעלה"]) ∧
    (start = 6 → day = 12 → day - start = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 52).take 5 = ["לקובעו", "חובה", "אפילו", "בזמן", "הזה"]) ∧
    (obligation false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.LeavenFromSixHours
