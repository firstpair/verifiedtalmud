import VerifiedTalmud.Catalog
/-! 11a:5–7. The handful, frankincense and incense become fit to be disqualified overnight once consecrated in a service vessel, and not before. The first flag marks consecration in a vessel, the second a substance that spoils overnight. The disputants (Rabba and Rav Ḥisda in the English) are not named in these paragraphs. Rabba answers that incense is different: its form remains the whole year, so even with inherent sanctity it is not disqualified by being left overnight. -/
namespace Talmud.IncenseKeepsItsFormAllYear
open Catalog

def paragraph5 : List String := ["אלא", "מאי", "קדושת", "הגוף", "היא", "אלא", "מעתה", "תיפסל", "בלינה", "אלמה", "תנן", "הקומץ", "והלבונה", "והקטורת", "ומנחת", "כהנים", "ומנחת", "כהן", "משוח", "ומנחת", "נסכים", "מועלים", "בהן", "משהוקדשו", "קדשו", "בכלי", "הוכשרו", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה"]
def paragraph6 : List String := ["קדשו", "בכלי", "אין", "לא", "קדשו", "בכלי", "לא"]
def paragraph7 : List String := ["אמר", "ליה", "לינה", "קאמרת", "שאני", "קטורת", "הואיל", "וצורתה", "בכל", "השנה", "כולה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev disqualifiedOvernight (inVessel spoils : Bool) : Bool := inVessel && spoils

theorem textualCase (v s : Bool) :
    ((words.drop 5).take 4 = ["אלא", "מעתה", "תיפסל", "בלינה"]) ∧
    (disqualifiedOvernight v s = true → v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

theorem consequence (v : Bool) :
    ((words.drop 46).take 5 = ["הואיל", "וצורתה", "בכל", "השנה", "כולה"]) ∧
    (disqualifiedOvernight v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.IncenseKeepsItsFormAllYear
