import VerifiedTalmud.Catalog
/-! 117a:2–3. The flag marks a person who needs the hide. Both report that Rabbi Shimon concedes the inevitable case. -/
namespace Talmud.HideNotNeeded
open Catalog

def paragraph2 : List String := ["והיא", "גופה", "מנלן", "אילימא", "דמדהיכא", "דאית", "ביה", "לא", "שדי", "להו", "איתויי", "נמי", "מייתינן", "מי", "דמי", "התם", "אדהכי", "והכי", "נפלה", "דליקה", "הכא", "אדהכא", "והכי", "לישדינן", "אלא", "אמר", "מר", "בר", "רב", "אשי", "לעולם", "כדאמרינן", "מעיקרא", "ודקא", "קשיא", "לך", "הכא", "טלטול", "והכא", "מלאכה", "כגון", "דלא", "קבעי", "ליה", "לעור"]
def paragraph3 : List String := ["והא", "אביי", "ורבא", "דאמרי", "תרוייהו", "מודה", "ר\"ש", "בפסיק", "רישיה", "ולא", "ימות", "דשקיל", "ליה", "בברזי:"]

def words : List String := paragraph2 ++ paragraph3
abbrev labor (needsHide : Bool) := needsHide
abbrev allowed (unintended inevitable : Bool) := unintended && !inevitable

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 26).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «abaye» then decide ((words.drop 46).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 47).take 1 = ["ורבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 5 = ["כגון", "דלא", "קבעי", "ליה", "לעור"]) ∧
    (labor n = false ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (u : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 4 = ["בפסיק", "רישיה", "ולא", "ימות"]) ∧
    (allowed u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.HideNotNeeded
