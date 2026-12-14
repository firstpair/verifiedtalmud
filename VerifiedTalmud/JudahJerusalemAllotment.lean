import VerifiedTalmud.Catalog
/-! 12a:2–3. Hold other requirements fixed and use the revised sacred-place exclusion. Only an ordinary site distinguishes the allotment premises. Under the amended reading, exclusion of a sacred place follows under either account of Jerusalem’s allotment. -/
namespace Talmud.JudahJerusalemAllotment
open Catalog

def paragraph2 : List String := ["ודכרכים", "אין", "מטמא", "בנגעים", "והתניא", "אחוזתכם", "אחוזתכם", "מטמאה", "בנגעים", "ואין", "ירושלים", "מטמאה", "בנגעים", "אמר", "ר'", "יהודה", "אני", "לא", "שמעתי", "אלא", "מקום", "מקדש", "בלבד", "הא", "בתי", "כנסיות", "ובתי", "מדרשות", "מטמאין", "בנגעים", "ואע\"ג", "דכרכים", "נינהו", "אימא", "אמר", "רבי", "יהודה", "אני", "לא", "שמעתי", "אלא", "מקום", "מקודש", "בלבד"]
def paragraph3 : List String := ["במאי", "קא", "מיפלגי", "תנא", "קמא", "סבר", "ירושלים", "לא", "נתחלקה", "לשבטים", "ורבי", "יהודה", "סבר", "ירושלים", "נתחלקה", "לשבטים"]

def words : List String := paragraph2 ++ paragraph3
abbrev affected (allotted sacred : Bool) := allotted && !sacred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 1 = ["יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 13 = ["תנא", "קמא", "סבר", "ירושלים", "לא", "נתחלקה", "לשבטים", "ורבי", "יהודה", "סבר", "ירושלים", "נתחלקה", "לשבטים"]) ∧
    (affected true s ≠ affected false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 7 = ["אני", "לא", "שמעתי", "אלא", "מקום", "מקודש", "בלבד"]) ∧
    (affected a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.JudahJerusalemAllotment
