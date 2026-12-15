import VerifiedTalmud.Catalog
/-! 76a:12–13. Service is in years, payments in zuz; the last argument is the sum set in the second statement. Either condition suffices. The later sum cancels the first, so two hundred no longer suffices. -/
namespace Talmud.TwoConditionsBeforeTwoPairs
open Catalog

def paragraph12 : List String := ["תנו", "רבנן", "אמר", "לה", "בפני", "שנים", "הרי", "זה", "גיטך", "על", "מנת", "שתשמשי", "את", "אבא", "ב'", "שנים", "וחזר", "ואמר", "לה", "בפני", "שנים", "הרי", "זה", "גיטך", "על", "מנת", "שתתני", "לי", "מאתים", "זוז", "לא", "ביטל", "דברי", "האחרון", "את", "הראשון", "רצתה", "משמשתו", "רצתה", "נותנת", "לו", "מאתים", "זוז"]
def paragraph13 : List String := ["אבל", "אמר", "לה", "בפני", "שנים", "הרי", "זה", "גיטך", "ע\"מ", "שתתני", "לי", "מאתים", "זוז", "וחזר", "ואמר", "לה", "בפני", "שנים", "הרי", "זה", "גיטך", "על", "מנת", "שתתני", "לי", "ג'", "מאות", "זוז", "ביטל", "דברי", "האחרון", "את", "הראשון", "ואין", "אחד", "מן", "הראשונים", "ואחד", "מן", "האחרונים", "מצטרפין"]

def words : List String := paragraph12 ++ paragraph13
abbrev divorced (served gave : Nat) (secondSum : Nat) : Bool := if secondSum = 300 then decide (gave ≥ 300) else decide (served ≥ 2) || decide (gave ≥ 200)

theorem textualCase  :
    ((words.drop 30).take 6 = ["לא", "ביטל", "דברי", "האחרון", "את", "הראשון"]) ∧
    (divorced 2 0 200 = true ∧ divorced 0 200 200 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 5 = ["ביטל", "דברי", "האחרון", "את", "הראשון"]) ∧
    (divorced 0 200 300 = false ∧ divorced 0 300 300 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoConditionsBeforeTwoPairs
