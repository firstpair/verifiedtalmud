import VerifiedTalmud.Catalog
/-! 3a:1–2. The flags mark the view that warning is permitted and reading kinnui as forewarning rather than anger. Both of them read kinnui as anger and hold that warning is forbidden; neither is named in this Hebrew paragraph. Kinnui means forewarning, as in “the Lord warned concerning His land”. On that reading warning is permitted. -/
namespace Talmud.KinnuiAsForewarning
open Catalog

def paragraph1 : List String := ["אלמא", "קסברי", "דאסור", "לקנאות"]
def paragraph2 : List String := ["ומאן", "דאמר", "מותר", "לקנאות", "מהו", "לשון", "קינוי", "אמר", "רב", "נחמן", "בר", "יצחק", "אין", "קינוי", "אלא", "לשון", "התראה", "וכן", "הוא", "אומר", "(יואל", "ב,", "יח)", "ויקנא", "ה'", "לארצו"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayWarn (permitView kinnuiIsWarning : Bool) : Bool := permitView && kinnuiIsWarning

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 12).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 4 = ["אלמא", "קסברי", "דאסור", "לקנאות"]) ∧
    (mayWarn false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 16).take 5 = ["אין", "קינוי", "אלא", "לשון", "התראה"]) ∧
    (mayWarn true true = true ∧ mayWarn p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.KinnuiAsForewarning
