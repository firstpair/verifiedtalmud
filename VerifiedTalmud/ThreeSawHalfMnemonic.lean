import VerifiedTalmud.Catalog
/-! 106b:18. Three. Saw, half, called. -/
namespace Talmud.ThreeSawHalfMnemonic
open Catalog

def words : List String := ["(סימן", "שלשה", "ראו", "וחצי", "וקראו)"]

abbrev words4676 : Nat := 4

theorem textualCase  :
    ((words.drop 0).take 2 = ["(סימן", "שלשה"]) ∧
    (words4676 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["ראו", "וחצי", "וקראו)"]) ∧
    (words4676 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeSawHalfMnemonic
