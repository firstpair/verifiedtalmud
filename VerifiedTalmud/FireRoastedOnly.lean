import VerifiedTalmud.Catalog
/-! 7:2:2. On fire. Not on a spit or in a pot. -/
namespace Talmud.FireRoastedOnly
open Catalog

def words : List String := ["הלכה:", "צְלִי", "אֵשׁ.", "לֹא", "צְלִי", "שְׁפוּד.", "לֹא", "צָלִי", "קְדֵירָה.", "לֹא", "צְלִי", "אֶסְכָלָה.", "לֹא", "צְלִי", "[מַתֶּכֶת.", "וְלֹא]", "כָל", "דָּבָר."]

abbrev valid2822 (method : String) : Bool := method == "fire"

theorem textualCase  :
    ((words.drop 0).take 3 = ["הלכה:", "צְלִי", "אֵשׁ."]) ∧
    (valid2822 "fire" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["לֹא", "צְלִי", "שְׁפוּד.", "לֹא", "צָלִי", "קְדֵירָה."]) ∧
    (valid2822 "pot" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FireRoastedOnly
