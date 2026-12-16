import VerifiedTalmud.Catalog
/-! 6b:17. The baraita construes “from there” spatially. For an otherwise eligible priest any place within the courtyard passes this location test. Hold priestly qualification separate from access to the courtyard. The place is shared but the requirement concerning the performer remains. -/
namespace Talmud.PlaceAndPerformerOfTheHandful
open Catalog

def words : List String := ["ותניא", "וקמץ", "משם", "ממקום", "שרגלי", "הזר", "עומדות"]

abbrev allowed178 (priest courtyard : Bool) := priest && courtyard

theorem textualCase (c : Bool) :
    ((words.drop 1).take 6 = ["וקמץ", "משם", "ממקום", "שרגלי", "הזר", "עומדות"]) ∧
    (allowed178 true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 3).take 4 = ["ממקום", "שרגלי", "הזר", "עומדות"]) ∧
    (allowed178 true c ≠ allowed178 false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PlaceAndPerformerOfTheHandful
