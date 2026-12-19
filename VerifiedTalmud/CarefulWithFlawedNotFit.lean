import VerifiedTalmud.Catalog
/-! 69b:6–7. Then Ezra had to check. Careful about the flawed, not the fit. -/
namespace Talmud.CarefulWithFlawedNotFit
open Catalog

def paragraph6 : List String := ["בשלמא", "למאן", "דאמר", "עלו", "היינו", "דכתיב", "(עזרא", "ח,", "טו)", "ואקבצם", "אל", "הנהר", "הבא", "על", "אחוה", "ונחנה", "שם", "ימים", "שלשה", "ואבינה", "בעם", "ובכהנים", "ומבני", "לוי", "לא", "מצאתי", "שם"]
def paragraph7 : List String := ["אלא", "למאן", "דאמר", "העלום", "הא", "מיזהר", "זהירי", "נהי", "דאיזהור", "בפסולים", "בכשירים", "לא", "איזדהור"]

def words : List String := paragraph6 ++ paragraph7
abbrev checkedFit3464 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["בשלמא", "למאן", "דאמר", "עלו"]) ∧
    (checkedFit3464 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["נהי", "דאיזהור", "בפסולים", "בכשירים", "לא", "איזדהור"]) ∧
    (checkedFit3464 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarefulWithFlawedNotFit
