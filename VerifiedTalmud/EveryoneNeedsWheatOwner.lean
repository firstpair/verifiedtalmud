import VerifiedTalmud.Catalog
/-! 145b:8. Aggada master. Wheat owner: Gemara. -/
namespace Talmud.EveryoneNeedsWheatOwner
open Catalog

def words : List String := ["תנו", "רבנן", "עתיר", "נכסין", "עתיר", "פומבי", "זה", "הוא", "בעל", "הגדות", "עתיר", "סלעים", "עתיר", "תקוע", "זהו", "בעל", "פלפול", "עתיר", "משח", "עתיר", "כמס", "זהו", "בעל", "שמועות", "הכל", "צריכין", "למרי", "חטיא", "גמרא"]

abbrev gemara5133 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 8 = ["עתיר", "נכסין", "עתיר", "פומבי", "זה", "הוא", "בעל", "הגדות"]) ∧
    (gemara5133 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["הכל", "צריכין", "למרי", "חטיא", "גמרא"]) ∧
    (gemara5133 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EveryoneNeedsWheatOwner
