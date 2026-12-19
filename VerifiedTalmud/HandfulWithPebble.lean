import VerifiedTalmud.Catalog
/-! 10b:8. In hand. Grain. -/
namespace Talmud.HandfulWithPebble
open Catalog

def words : List String := ["קמץ", "ועלה", "בידו", "צרור", "או", "גרגר", "מלח"]

abbrev asked5425 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["קמץ", "ועלה", "בידו", "צרור"]) ∧
    (asked5425 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["או", "גרגר", "מלח"]) ∧
    (asked5425 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandfulWithPebble
