import VerifiedTalmud.Catalog
/-! 16b:5. The cited exception makes release available, without implying that release already occurred. The auxiliary flag represents any independent route to undo the impediment. -/
namespace Talmud.AnnulmentAndThePurposeOfTheVow
open Catalog

def words : List String := ["אלא", "זאת", "ועוד", "אחרת", "אהא", "אבל", "אונס", "לא", "דהיכא", "אמרינן", "על", "דעת", "רבים", "אין", "לו", "הפרה", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "יש", "לו", "הפרה"]

abbrev available60 (mitzvah : Bool) := mitzvah
abbrev permanent60 (mitzvah otherRoute : Bool) := !(available60 mitzvah || otherRoute)

theorem textualCase (r : Bool) :
    ((words.drop 10).take 14 = ["על", "דעת", "רבים", "אין", "לו", "הפרה", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "יש", "לו", "הפרה"]) ∧
    (permanent60 true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 16).take 8 = ["לדבר", "הרשות", "אבל", "לדבר", "מצוה", "יש", "לו", "הפרה"]) ∧
    (permanent60 false r ≠ permanent60 true r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AnnulmentAndThePurposeOfTheVow
