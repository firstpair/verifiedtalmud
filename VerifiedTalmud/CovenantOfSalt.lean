import VerifiedTalmud.Catalog
/-! 20a:4–5. As if repeated. Salt every offering. -/
namespace Talmud.CovenantOfSalt
open Catalog

def paragraph4 : List String := ["ואי", "בעית", "אימא", "כיון", "דכתיבא", "ביה", "ברית", "כמאן", "דתנא", "ביה", "קרא", "דמיא"]
def paragraph5 : List String := ["ולא", "תנא", "ביה", "קרא", "והכתיב", "(ויקרא", "ב,", "יג)", "וכל", "קרבן", "מנחתך", "במלח", "תמלח", "ההוא", "מיבעי", "ליה", "לכדתניא", "אילו", "נאמר", "קרבן", "במלח", "שומע", "אני", "אפילו", "עצים", "ודם", "שנקראו", "קרבן"]

def words : List String := paragraph4 ++ paragraph5
abbrev covenant4602 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 4 = ["כיון", "דכתיבא", "ביה", "ברית"]) ∧
    (covenant4602 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 5 = ["וכל", "קרבן", "מנחתך", "במלח", "תמלח"]) ∧
    (covenant4602 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CovenantOfSalt
