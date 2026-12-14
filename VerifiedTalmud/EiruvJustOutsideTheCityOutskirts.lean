import VerifiedTalmud.Catalog
/-! 60b:7–8. He gains that one cubit beyond and loses the whole city, which no longer counts as four cubits when his measure ends inside it. The paragraph names no one. The first flag marks an eiruv outside the outskirts, the second that his measure of two thousand cubits ends in the middle of the city. Only then does he lose the city; when it ends at the city’s far end he keeps it. -/
namespace Talmud.EiruvJustOutsideTheCityOutskirts
open Catalog

def paragraph7 : List String := ["מה", "שנשכר", "הוא", "מפסיד:", "מה", "שנשכר", "ותו", "לא", "והתניא", "הנותן", "את", "עירובו", "בתוך", "עיבורה", "של", "עיר", "לא", "עשה", "ולא", "כלום", "נתנו", "חוץ", "לעיבורה", "של", "עיר", "אפילו", "אמה", "אחת", "משתכר", "אותה", "אמה", "ומפסיד", "את", "כל", "העיר", "כולה", "מפני", "שמדת", "העיר", "עולה", "לו", "במדת", "התחום"]
def paragraph8 : List String := ["לא", "קשיא", "כאן", "שכלתה", "מדתו", "בחצי", "העיר", "כאן", "שכלתה", "מדתו", "בסוף", "העיר"]

def words : List String := paragraph7 ++ paragraph8
abbrev losesCity (outsideOutskirts measureEndsMidCity : Bool) : Bool := outsideOutskirts && measureEndsMidCity
abbrev cubitsGained (outsideBy : Nat) : Nat := outsideBy

theorem textualCase  :
    ((words.drop 28).take 8 = ["משתכר", "אותה", "אמה", "ומפסיד", "את", "כל", "העיר", "כולה"]) ∧
    (cubitsGained 1 = 1 ∧ losesCity true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o m : Bool) :
    ((words.drop 45).take 10 = ["כאן", "שכלתה", "מדתו", "בחצי", "העיר", "כאן", "שכלתה", "מדתו", "בסוף", "העיר"]) ∧
    (losesCity o m = true ↔ (o = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

end Talmud.EiruvJustOutsideTheCityOutskirts
