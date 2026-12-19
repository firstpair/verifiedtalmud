import VerifiedTalmud.Catalog
/-! 45b:13–15. Desecration. From impurity. -/
namespace Talmud.LeftoverFromImpurity
open Catalog

def paragraph13 : List String := ["אשכחן", "טומאה", "נותר", "מנלן", "אתי", "חילול", "חילול", "מטומאה"]
def paragraph14 : List String := ["ולילף", "עון", "עון", "מפיגול"]
def paragraph15 : List String := ["מסתברא", "מטומאה", "הוי", "ליה", "למילף", "שכן", "גז\"ל", "סימן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev fromImpurity5325 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 4 = ["אתי", "חילול", "חילול", "מטומאה"]) ∧
    (fromImpurity5325 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["מסתברא", "מטומאה", "הוי", "ליה", "למילף"]) ∧
    (fromImpurity5325 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeftoverFromImpurity
