import VerifiedTalmud.Catalog
/-! 90a:5–6. The verse also says “matter”, so a husband may divorce for any matter; the flags mark Beit Hillel’s view, unseemly conduct and another matter. Had only “unseemly” been written, one might say she leaves for unseemly conduct but not for another matter; “matter” is needed for that. Beit Shammai read only unseemly conduct as grounds. -/
namespace Talmud.UnseemlyMatterBothWords
open Catalog

def paragraph5 : List String := ["גמ׳", "תניא", "אמרו", "בית", "הלל", "לבית", "שמאי", "והלא", "כבר", "נאמר", "דבר", "אמרו", "להם", "ב\"ש", "והלא", "כבר", "נאמר", "ערות"]
def paragraph6 : List String := ["אמרו", "להם", "ב\"ה", "אם", "נאמר", "ערות", "ולא", "נאמר", "דבר", "הייתי", "אומר", "משום", "ערוה", "תצא", "משום", "דבר", "לא", "תצא", "לכך", "נאמר", "דבר", "ואילו", "נאמר", "דבר", "ולא", "נאמר", "ערות", "הייתי", "אומר", "משום", "דבר", "תנשא", "לאחר", "ומשום", "ערוה", "לא", "תנשא", "לאחר", "לכך", "נאמר", "ערות"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayDivorce (hillelView unseemly otherMatter : Bool) : Bool := unseemly || (hillelView && otherMatter)

theorem textualCase (h o : Bool) :
    ((words.drop 7).take 4 = ["והלא", "כבר", "נאמר", "דבר"]) ∧
    (mayDivorce true false true = true ∧ mayDivorce h true o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 29).take 7 = ["משום", "ערוה", "תצא", "משום", "דבר", "לא", "תצא"]) ∧
    (mayDivorce false false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.UnseemlyMatterBothWords
