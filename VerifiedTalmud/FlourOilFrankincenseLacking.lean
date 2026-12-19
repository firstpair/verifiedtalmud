import VerifiedTalmud.Catalog
/-! 9a:1–2. Excluded. Extra verse. -/
namespace Talmud.FlourOilFrankincenseLacking
open Catalog

def paragraph1 : List String := ["והתניא", "(ויקרא", "ב,", "ב)", "מסלתה", "ומשמנה", "על", "כל", "לבונתה", "פרט", "שחסרה", "סלתה", "וחסרה", "שמנה", "וחסרה", "לבונתה"]
def paragraph2 : List String := ["אמרי", "התם", "כתיב", "והנותרת", "קרא", "יתירא", "כתיב"]

def words : List String := paragraph1 ++ paragraph2
abbrev extra5616 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 7 = ["פרט", "שחסרה", "סלתה", "וחסרה", "שמנה", "וחסרה", "לבונתה"]) ∧
    (extra5616 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["התם", "כתיב", "והנותרת", "קרא", "יתירא", "כתיב"]) ∧
    (extra5616 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlourOilFrankincenseLacking
