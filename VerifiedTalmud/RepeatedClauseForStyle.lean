import VerifiedTalmud.Catalog
/-! 35b:8–10. The flags say whether the clause is needed for law and whether it is stated for the flow of the mishna. Since the tanna wanted to teach offering them up outside, he stated it too. -/
namespace Talmud.RepeatedClauseForStyle
open Catalog

def paragraph8 : List String := ["לא", "לא", "מפגלין", "את", "הזבח", "ולא", "מתפגלין", "מחמת", "עצמן", "א\"ה", "הא", "דקתני", "סיפא", "כולן", "לא", "מפגלין", "ולא", "מתפגלין", "הא", "תו", "למה", "לי"]
def paragraph9 : List String := ["וליטעמיך", "אין", "חייבין", "עליו", "משום", "פיגול", "הא", "תו", "למה", "לי", "אלא", "איידי", "דבעי", "למיתנא", "נותר", "וטמא", "תנא", "פיגול"]
def paragraph10 : List String := ["הכא", "נמי", "איידי", "דבעי", "למיתני", "המעלה", "מהן", "בחוץ", "תנא", "נמי", "וכולן", "לא", "מפגלין", "ולא", "מתפגלין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev stated2400 (needed forStyle : Bool) : Bool := needed || forStyle

theorem textualCase  :
    ((words.drop 9).take 13 = ["א\"ה", "הא", "דקתני", "סיפא", "כולן", "לא", "מפגלין", "ולא", "מתפגלין", "הא", "תו", "למה", "לי"]) ∧
    (stated2400 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 8 = ["איידי", "דבעי", "למיתני", "המעלה", "מהן", "בחוץ", "תנא", "נמי"]) ∧
    (stated2400 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepeatedClauseForStyle
