import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoProposedCasesForTheGoatOffering
/-! 7b:13–14. Limit the test to the circumstances proposed for idolatry. The next folio uses the same missing warning or missing awareness distinction for other offenses. This tests a proposed inclusion in the discussion of atonement. Keep warning and awareness fixed. Only a mismatch makes the two branches differ. -/
namespace Talmud.IdolatryAndTheTwoMissingConditions
open Catalog

def paragraph13 : List String := ["האי", "ע\"ז", "היכי", "דמי", "אי", "במזיד", "בר", "קטלא", "הוא", "אי", "בשוגג", "בר", "קרבן", "הוא"]
def paragraph14 : List String := ["במזיד", "ולא", "אתרו", "ביה", "בשוגג", "ולא", "אתיידע", "ליה"]

def words : List String := paragraph13 ++ paragraph14
abbrev ordinary1443 (intent warned aware : Bool) := (intent && warned) || (!intent && aware)
abbrev candidate1443 := Talmud.TwoProposedCasesForTheGoatOffering.candidate1419

theorem textualCase (i w a : Bool) :
    ((words.drop 4).take 10 = ["אי", "במזיד", "בר", "קטלא", "הוא", "אי", "בשוגג", "בר", "קרבן", "הוא"] ∧
     (words.drop 14).take 8 = ["במזיד", "ולא", "אתרו", "ביה", "בשוגג", "ולא", "אתיידע", "ליה"]) ∧
    (candidate1443 i w a = !ordinary1443 i w a) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> cases a <;> decide

theorem consequence (w a : Bool) :
    ((words.drop 14).take 8 = ["במזיד", "ולא", "אתרו", "ביה", "בשוגג", "ולא", "אתיידע", "ליה"]) ∧
    (candidate1443 true w a ≠ candidate1443 false w a ↔ w ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.IdolatryAndTheTwoMissingConditions
