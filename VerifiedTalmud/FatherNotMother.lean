import VerifiedTalmud.Catalog
/-! 30b:15. The flag says whether the parent is the father. Women would then be obligated, but the mother is not. -/
namespace Talmud.FatherNotMother
open Catalog

def words : List String := ["כל", "מצות", "האב", "על", "הבן", "וכו'", "מאי", "כל", "מצות", "האב", "על", "הבן", "אילימא", "כל", "מצותא", "דמיחייב", "אבא", "למיעבד", "לבריה", "נשים", "חייבות", "והתניא", "האב", "חייב", "בבנו", "למולו", "ולפדותו", "אביו", "אין", "אמו", "לא"]

abbrev obligated2241 (father : Bool) := father

theorem textualCase  :
    ((words.drop 22).take 9 = ["האב", "חייב", "בבנו", "למולו", "ולפדותו", "אביו", "אין", "אמו", "לא"]) ∧
    (obligated2241 true = true ∧ obligated2241 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 9 = ["אילימא", "כל", "מצותא", "דמיחייב", "אבא", "למיעבד", "לבריה", "נשים", "חייבות"]) ∧
    (obligated2241 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherNotMother
