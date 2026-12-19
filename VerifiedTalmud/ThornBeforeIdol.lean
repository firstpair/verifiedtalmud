import VerifiedTalmud.Catalog
/-! 12a:8–9. The flag says whether seen; not bend. Permitted. -/
namespace Talmud.ThornBeforeIdol
open Catalog

def paragraph8 : List String := ["ישב", "לו", "קוץ", "בפני", "עבודת", "כוכבים", "לא", "ישחה", "ויטלנה", "מפני", "שנראה", "כמשתחוה", "לעבודת", "כוכבים", "ואם", "אינו", "נראה", "מותר", "נתפזרו", "לו", "מעותיו", "בפני", "עבודת", "כוכבים", "לא", "ישחה", "ויטלם", "מפני", "שנראה", "כמשתחוה", "לעבודת", "כוכבים", "ואם", "אינו", "נראה", "מותר"]
def paragraph9 : List String := ["מעיין", "המושך", "לפני", "עבודת", "כוכבים", "לא", "ישחה", "וישתה", "מפני", "שנראה", "כמשתחוה", "לעבודת", "כוכבים", "ואם", "אינו", "נראה", "מותר", "פרצופות", "המקלחין", "מים", "לכרכין", "לא", "יניח", "פיו", "על", "פיהם", "וישתה", "מפני", "שנראה", "כמנשק", "לעבודת", "כוכבים", "כיוצא", "בו", "לא", "יניח", "פיו", "על", "סילון", "וישתה", "מפני", "הסכנה"]

def words : List String := paragraph8 ++ paragraph9
abbrev bend5039 (seen : Bool) : Bool := !seen

theorem textualCase  :
    ((words.drop 0).take 9 = ["ישב", "לו", "קוץ", "בפני", "עבודת", "כוכבים", "לא", "ישחה", "ויטלנה"]) ∧
    (bend5039 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["ואם", "אינו", "נראה", "מותר"]) ∧
    (bend5039 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThornBeforeIdol
