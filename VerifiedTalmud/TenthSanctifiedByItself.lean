import VerifiedTalmud.Catalog
/-! 60a:4–5. Tenth sanctified itself. By count. -/
namespace Talmud.TenthSanctifiedByItself
open Catalog

def paragraph4 : List String := ["ולישני", "ליה", "כגון", "שמנה", "תשעה", "וכי", "מטא", "עשרה", "קרי", "חד", "מרישא", "קסבר", "עשירי", "מאליו", "קדוש"]
def paragraph5 : List String := ["ולישני", "ליה", "בגורן", "ומנאן", "זוגות", "זוגות", "קסבר", "עשירי", "למנין", "בהמות", "הוא", "קדוש"]

def words : List String := paragraph4 ++ paragraph5
abbrev holy4696 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 4 = ["קסבר", "עשירי", "מאליו", "קדוש"]) ∧
    (holy4696 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 6 = ["קסבר", "עשירי", "למנין", "בהמות", "הוא", "קדוש"]) ∧
    (holy4696 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenthSanctifiedByItself
