import VerifiedTalmud.Catalog
/-! 30a:12–16. Apply the lower of the two prices even absent an express stipulation. Both prices use the same units. After that year test recovery by separation alone. Availability and continued expectation of recovery are required. -/
namespace Talmud.TheLowerRateForFutureGifts
open Catalog

def paragraph12 : List String := ["ופוסק", "עמהן", "כשער", "הזול", "ואין", "בו", "משום", "רבית", "ואין", "שביעית", "משמטתו"]
def paragraph13 : List String := ["ואם", "בא", "לחזור", "אינו", "חוזר", "נתייאשו", "הבעלים", "אין", "מפריש", "עליהם", "לפי", "שאין", "מפרישין", "על", "האבוד"]
def paragraph14 : List String := ["אמר", "מר", "פוסק", "עמהם", "כשער", "הזול", "פשיטא", "הא", "קא", "משמע", "לן", "אף", "על", "פי", "שלא", "פסק", "כמי", "שפסק", "דמי"]
def paragraph15 : List String := ["ואין", "בו", "משום", "רבית", "מאי", "טעמא", "כיון", "דכי", "לית", "ליה", "לא", "יהיב", "ליה", "כי", "אית", "ליה", "נמי", "אין", "בו", "משום", "רבית"]
def paragraph16 : List String := ["ואין", "שביעית", "משמטתו", "דלא", "קרינא", "ביה", "(דברים", "טו,", "ב)", "לא", "יגוש"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev rate (loan delivery : Nat) := min loan delivery
abbrev collect (available abandoned : Bool) := available && !abandoned

theorem textualCase (l d : Nat) :
    ((words.drop 0).take 4 = ["ופוסק", "עמהן", "כשער", "הזול"] ∧
     (words.drop 37).take 8 = ["אף", "על", "פי", "שלא", "פסק", "כמי", "שפסק", "דמי"]) ∧
    ((rate l d = l ↔ l ≤ d) ∧ (rate l d = d ↔ d ≤ l)) := by
  refine ⟨by decide, ?_⟩
  unfold rate; omega

theorem consequence (a d : Bool) :
    ((words.drop 16).take 5 = ["נתייאשו", "הבעלים", "אין", "מפריש", "עליהם"] ∧
     (words.drop 51).take 7 = ["כיון", "דכי", "לית", "ליה", "לא", "יהיב", "ליה"] ∧
     (words.drop 69).take 8 = ["דלא", "קרינא", "ביה", "(דברים", "טו,", "ב)", "לא", "יגוש"]) ∧
    (collect a d = true ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.TheLowerRateForFutureGifts
