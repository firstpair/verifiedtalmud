import VerifiedTalmud.Catalog
/-! 69a:6. Lime. White like bones. -/
namespace Talmud.GravesMarkedWithLime
open Catalog

def words : List String := ["ושל", "קברות", "בסיד", "סימנא", "דחיור", "כעצמות", "וממחה", "ושופך", "כי", "היכי", "דניחוור", "טפי"]

abbrev lime4170 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ושל", "קברות", "בסיד"]) ∧
    (lime4170 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["סימנא", "דחיור", "כעצמות"]) ∧
    (lime4170 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GravesMarkedWithLime
