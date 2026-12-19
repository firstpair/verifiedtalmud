import VerifiedTalmud.Catalog
/-! 105a:1. The borrower loses. The borrower’s. -/
namespace Talmud.TwoDealsOneDocument
open Catalog

def words : List String := ["תרי", "עיסקי", "וחד", "שטרא", "פסידא", "דלוה"]

abbrev loserBorrower3692 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["תרי", "עיסקי", "וחד", "שטרא"]) ∧
    (loserBorrower3692 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["פסידא", "דלוה"]) ∧
    (loserBorrower3692 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDealsOneDocument
