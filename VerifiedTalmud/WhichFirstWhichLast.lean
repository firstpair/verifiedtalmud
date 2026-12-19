import VerifiedTalmud.Catalog
/-! 90a:5. No. First or last. -/
namespace Talmud.WhichFirstWhichLast
open Catalog

def words : List String := ["ומי", "ידע", "אי", "האי", "קמא", "אי", "האי", "בתרא"]

abbrev known4955 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומי", "ידע"]) ∧
    (known4955 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["אי", "האי", "קמא", "אי", "האי", "בתרא"]) ∧
    (known4955 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichFirstWhichLast
