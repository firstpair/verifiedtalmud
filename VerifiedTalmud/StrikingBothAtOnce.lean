import VerifiedTalmud.Catalog
/-! 101a:1–3. A true flag marks striking or cursing both possible fathers at once. The second teaching states only that he is exempt for both at once. Its treatment of consecutive acts is left open by the second flag. -/
namespace Talmud.StrikingBothAtOnce
open Catalog

def paragraph1 : List String := ["היו", "שניהם", "כהנים", "וכו':", "תנו", "רבנן", "הכה", "זה", "וחזר", "והכה", "זה", "קלל", "זה", "וחזר", "וקלל", "זה", "קלל", "שניהם", "בבת", "אחת", "הכה", "שניהם", "בבת", "אחת", "חייב", "רבי", "יהודה", "אומר", "בבת", "אחת", "חייב", "בזה", "אחר", "זה", "פטור"]
def paragraph2 : List String := ["והתניא", "רבי", "יהודה", "אומר", "פטור", "בבת", "אחת", "תרי", "תנאי", "אליבא", "דרבי", "יהודה"]
def paragraph3 : List String := ["מאי", "טעמא", "דמאן", "דפטר", "אמר", "רבי", "חנינא", "נאמר", "ברכה", "למטה", "ונאמר", "ברכה", "למעלה", "מה", "למעלה", "שאין", "בה", "שותפות", "אף", "למטה", "שאין", "בה", "שותפות", "ואיתקש", "הכאה", "לקללה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev firstTeaching (together : Bool) := together
abbrev secondTeaching (together consecutive : Bool) := !together && consecutive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 4 = ["רבי", "יהודה", "אומר", "בבת"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 51).take 3 = ["אמר", "רבי", "חנינא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 28).take 7 = ["בבת", "אחת", "חייב", "בזה", "אחר", "זה", "פטור"]) ∧
    (firstTeaching t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 42).take 5 = ["תרי", "תנאי", "אליבא", "דרבי", "יהודה"]) ∧
    (secondTeaching true c = false ∧ firstTeaching true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StrikingBothAtOnce
