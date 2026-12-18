import VerifiedTalmud.Catalog
/-! 84b:1–2. The flag says whether the latter clause requires a widow. Because of the latter clause. -/
namespace Talmud.WidowBecauseOfTheLatterClause
open Catalog

def paragraph1 : List String := ["וכי", "תימא", "קסבר", "האי", "תנא", "נישואין", "הראשונים", "מפילין", "הרי", "חלל", "שנשא", "כשרה", "ולא", "אמרינן", "נישואין", "הראשונים", "מפילין"]
def paragraph2 : List String := ["הא", "ודאי", "משום", "סיפא", "משום", "דקבעי", "למיתנא", "סיפא", "כ\"ג", "שנשא", "את", "האלמנה", "יש", "לו", "אח", "כ\"ג", "או", "כהן", "הדיוט", "דוקא", "אלמנה", "אבל", "בתולה", "חזיא", "ליה", "משום", "הכי", "קתני", "אלמנה"]

def words : List String := paragraph1 ++ paragraph2
abbrev widowNeeded3190 (latterClause : Bool) : Bool := latterClause

theorem textualCase  :
    ((words.drop 0).take 8 = ["וכי", "תימא", "קסבר", "האי", "תנא", "נישואין", "הראשונים", "מפילין"]) ∧
    (widowNeeded3190 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["הא", "ודאי", "משום", "סיפא"]) ∧
    (widowNeeded3190 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowBecauseOfTheLatterClause
