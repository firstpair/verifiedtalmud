import VerifiedTalmud.Catalog
/-! 11b:9. Disqualified. His acquisition. -/
namespace Talmud.SlaveIsHisAcquisition
open Catalog

def words : List String := ["אמר", "להם", "והרי", "הוא", "פוסל", "את", "עבדו", "מן", "התרומה", "כשם", "שהוא", "פוסל", "את", "אשתו", "אמרו", "לו", "מפני", "שהוא", "קניינו:"]

abbrev disqualifies4111 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 7 = ["והרי", "הוא", "פוסל", "את", "עבדו", "מן", "התרומה"]) ∧
    (disqualifies4111 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["מפני", "שהוא", "קניינו:"]) ∧
    (disqualifies4111 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveIsHisAcquisition
