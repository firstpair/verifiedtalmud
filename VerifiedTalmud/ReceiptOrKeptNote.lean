import VerifiedTalmud.Catalog
/-! 79a:1–2. A true flag marks a practice of writing receipts. Count the paid creditor and the second creditor to whom the note is shown. -/
namespace Talmud.ReceiptOrKeptNote
open Catalog

def paragraph1 : List String := ["עד", "שיאמר", "לוה", "פרעתי", "ולא", "פרעתי"]
def paragraph2 : List String := ["רבא", "אמר", "דכולי", "עלמא", "מודה", "בשטר", "שכתבו", "שצריך", "לקיימו", "והכא", "בכותבין", "שובר", "קמיפלגי", "תנא", "קמא", "סבר", "כותבין", "שובר", "ורבי", "יהודה", "סבר", "אין", "כותבין", "שובר", "רב", "אשי", "אמר", "מפני", "שצריך", "להראותו", "לבעל", "חוב", "שני", "דאמר", "ליה", "חזי", "גברא", "דפרע", "אנא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev noteNeeded (receiptWritten : Bool) := !receiptWritten

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 2 = ["ורבי", "יהודה"]) else
  if p = «rav-ashi» then decide ((words.drop 31).take 1 = ["אשי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 11 = ["תנא", "קמא", "סבר", "כותבין", "שובר", "ורבי", "יהודה", "סבר", "אין", "כותבין", "שובר"]) ∧
    (noteNeeded r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 6 = ["מפני", "שצריך", "להראותו", "לבעל", "חוב", "שני"]) ∧
    (p = 1 → s = 1 → p + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ReceiptOrKeptNote
