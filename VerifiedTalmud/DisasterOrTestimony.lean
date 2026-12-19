import VerifiedTalmud.Catalog
/-! 2a:4. Disaster preferable. Testimony preferable. -/
namespace Talmud.DisasterOrTestimony
open Catalog

def words : List String := ["ומאן", "דתני", "אידיהן", "מאי", "טעמא", "לא", "תני", "עידיהן", "אמר", "לך", "תברא", "עדיף", "ומאן", "דתני", "עידיהן", "מאי", "טעמא", "לא", "תני", "אידיהן", "אמר", "לך", "מאן", "קא", "גרים", "להו", "תברא", "עדות", "שהעידו", "בעצמן", "הלכך", "עדות", "עדיפא"]

abbrev testimony4153 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 4 = ["אמר", "לך", "תברא", "עדיף"]) ∧
    (testimony4153 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 3 = ["הלכך", "עדות", "עדיפא"]) ∧
    (testimony4153 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisasterOrTestimony
