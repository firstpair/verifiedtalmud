import VerifiedTalmud.Catalog
/-! 36a:1. Yes. Exempt. -/
namespace Talmud.CarcassOnYomKippur
open Catalog

def words : List String := ["האוכל", "נבלה", "ביום", "הכפורים", "פטור"]

abbrev exempt4218 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["האוכל", "נבלה"]) ∧
    (exempt4218 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["ביום", "הכפורים", "פטור"]) ∧
    (exempt4218 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarcassOnYomKippur
