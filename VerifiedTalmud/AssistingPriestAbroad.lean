import VerifiedTalmud.Catalog
/-! 27a:5. The first flag marks teruma of the Land of Israel, the second that the priest helped at the threshing floor to receive it. He gave it to his attendant, a priest who served him, the case Rava permits. -/
namespace Talmud.AssistingPriestAbroad
open Catalog

def words : List String := ["אמר", "רבא", "תרומת", "חוצה", "לארץ", "אין", "בה", "משום", "כהן", "המסייע", "בבית", "הגרנות", "רב", "חמא", "יהיב", "ליה", "לשמעיה"]

abbrev assistForbidden (inLand assisted : Bool) := inLand && assisted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-hama» then decide ((words.drop 12).take 2 = ["רב", "חמא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 5).take 7 = ["אין", "בה", "משום", "כהן", "המסייע", "בבית", "הגרנות"]) ∧
    (assistForbidden false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 12).take 5 = ["רב", "חמא", "יהיב", "ליה", "לשמעיה"]) ∧
    (assistForbidden false true = false ∧ assistForbidden true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AssistingPriestAbroad
