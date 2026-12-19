import VerifiedTalmud.Catalog
/-! 14a:11. Using Rava’s restriction at 14a:12, the dispute about cutting hair during the festival concerns profit beyond bare support. Rabbi Yehuda’s rationale is departure without leave. The two views permit the haircut for a livelihood and prohibit it for pleasure. -/
namespace Talmud.HaircutAfterForeignTravel
open Catalog

def words : List String := ["ממדינת", "הים:", "מתניתין", "דלא", "כר'", "יהודה", "דתניא", "ר'", "יהודה", "אומר", "הבא", "ממדינת", "הים", "לא", "יגלח", "מפני", "שיצא", "שלא", "ברשות"]

def context14ap12 : List String := ["אמר", "רבא", "לשוט", "דברי", "הכל", "אסור", "למזונות", "דברי", "הכל", "מותר", "לא", "נחלקו", "אלא", "להרויחא", "מר", "מדמי", "ליה", "כלשוט", "ומר", "מדמי", "ליה", "כלמזונות"]
inductive Purpose where
  | pleasure | livelihood | profit
  deriving DecidableEq
def permitted (yehuda : Bool) : Purpose → Bool
  | .pleasure => false
  | .livelihood => true
  | .profit => !yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (p : Purpose) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 4 = ["מתניתין", "דלא", "כר'", "יהודה"]) ∧
    (((context14ap12.drop 2).take 12 = ["לשוט", "דברי", "הכל", "אסור", "למזונות", "דברי", "הכל", "מותר", "לא", "נחלקו", "אלא", "להרויחא"]) ∧ (permitted true p ≠ permitted false p ↔ p = .profit)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 9 = ["הבא", "ממדינת", "הים", "לא", "יגלח", "מפני", "שיצא", "שלא", "ברשות"]) ∧
    (((context14ap12.drop 2).take 12 = ["לשוט", "דברי", "הכל", "אסור", "למזונות", "דברי", "הכל", "מותר", "לא", "נחלקו", "אלא", "להרויחא"]) ∧ (permitted y .livelihood = true ∧ permitted y .pleasure = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.HaircutAfterForeignTravel
