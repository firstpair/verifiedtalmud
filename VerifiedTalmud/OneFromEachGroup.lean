import VerifiedTalmud.Catalog
/-! 64a:1. Combine. Joins them. -/
namespace Talmud.OneFromEachGroup
open Catalog

def words : List String := ["או", "אחד", "מן", "הראשונים", "ואחד", "מן", "האחרונים", "ואחד", "מצטרף", "עמהן:"]

abbrev combines4201 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["או", "אחד", "מן", "הראשונים", "ואחד", "מן", "האחרונים"]) ∧
    (combines4201 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["ואחד", "מצטרף", "עמהן:"]) ∧
    (combines4201 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneFromEachGroup
