import VerifiedTalmud.Catalog
/-! 58a:5–6. The flag says leaven rather than honey. No, so both verses are needed. -/
namespace Talmud.LeavenAndHoney
open Catalog

def paragraph5 : List String := ["ושתי", "הלחם", "לא", "יקרבו", "נדבה", "והתניא", "אם", "נאמר", "(ויקרא", "ב,", "יא)", "כל", "שאור", "למה", "נאמר", "כל", "דבש", "ואם", "נאמר", "כל", "דבש", "למה", "נאמר", "כל", "שאור", "מפני", "שיש", "בשאור", "מה", "שאין", "בדבש", "ויש", "בדבש", "מה", "שאין", "בשאור"]
def paragraph6 : List String := ["שאור", "הותר", "מכללו", "במקדש", "דבש", "לא", "הותר", "מכללו", "במקדש"]

def words : List String := paragraph5 ++ paragraph6
abbrev permittedInTemple2277 (leaven : Bool) := leaven

theorem textualCase  :
    ((words.drop 36).take 4 = ["שאור", "הותר", "מכללו", "במקדש"]) ∧
    (permittedInTemple2277 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 40).take 5 = ["דבש", "לא", "הותר", "מכללו", "במקדש"]) ∧
    (permittedInTemple2277 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavenAndHoney
