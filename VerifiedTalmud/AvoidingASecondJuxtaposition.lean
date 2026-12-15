import VerifiedTalmud.Catalog
/-! 41a:5–6. Fix a rule initially learned by juxtaposition. The additional wording can give it the status of a rule written directly. Test only the restriction on successive juxtapositions, without asserting sufficiency for other forms of inference. -/
namespace Talmud.AvoidingASecondJuxtaposition
open Catalog

def paragraph5 : List String := ["ופר", "העלם", "דבר", "של", "צבור", "בגופיה", "לא", "כתיב", "בהיקשא", "אתי", "איצטריך", "לפר"]
def paragraph6 : List String := ["למיהוי", "כמאן", "דכתיב", "ביה", "בגופיה", "ולא", "ליהוי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]

def words : List String := paragraph5 ++ paragraph6
abbrev canTeach (explicitText treatedWritten : Bool) := explicitText || treatedWritten

theorem textualCase (t : Bool) :
    ((words.drop 0).take 10 = ["ופר", "העלם", "דבר", "של", "צבור", "בגופיה", "לא", "כתיב", "בהיקשא", "אתי"] ∧
     (words.drop 12).take 5 = ["למיהוי", "כמאן", "דכתיב", "ביה", "בגופיה"]) ∧
    (canTeach false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    ((words.drop 17).take 8 = ["ולא", "ליהוי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]) ∧
    (canTeach e true ≠ canTeach e false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AvoidingASecondJuxtaposition
