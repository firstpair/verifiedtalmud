import VerifiedTalmud.Catalog
/-! 68b:12–13. The flags mark a local custom to add the wage and the view of Rabban Shimon ben Gamliel, who instead assesses the calf with its mother. He is taken to be Rabban Shimon ben Gamliel II, the usual one of baraitot. For him the dung the raiser keeps pays for his labor and food; the other Tanna says the dung is ownerless. -/
namespace Talmud.CalfAssessedWithItsMother
open Catalog

def paragraph12 : List String := ["תנו", "רבנן", "מקום", "שנהגו", "להעלות", "שכר", "כתף", "למעות", "לבהמה", "מעלין", "ואין", "משנין", "ממנהג", "המדינה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "שמין", "עגל", "עם", "אמו", "וסיח", "עם", "אמו", "ואפילו", "במקום", "שנהגו", "להעלות", "שכר", "כתף", "למעות"]
def paragraph13 : List String := ["ורשב\"ג", "לא", "בעי", "שכר", "עמלו", "ומזונו", "איכא", "גללים", "ואידך", "גללים", "אפקורי", "מפקיר", "להו:"]

def words : List String := paragraph12 ++ paragraph13
abbrev addPorterWage (custom rsgView : Bool) := custom && !rsgView
abbrev laborPaidBy (dungKept rsgView : Bool) := rsgView && dungKept

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 5 = ["מקום", "שנהגו", "להעלות", "שכר", "כתף"]) ∧
    (addPorterWage true false = true ∧ addPorterWage false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 38).take 3 = ["ומזונו", "איכא", "גללים"]) ∧
    (laborPaidBy true true = true ∧ laborPaidBy false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CalfAssessedWithItsMother
