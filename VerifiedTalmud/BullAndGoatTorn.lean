import VerifiedTalmud.Catalog
/-! 67b:13. Tears them first. Removes the portions and burns them. -/
namespace Talmud.BullAndGoatTorn
open Catalog

def words : List String := ["מתני׳", "בא", "לו", "אצל", "פר", "ושעיר", "הנשרפין", "קרען", "והוציא", "את", "אימוריהן", "נתנן", "במגיס", "והקטירן", "על", "גבי", "המזבח"]

abbrev steps2938 : List String := ["tear","remove portions","bowl","burn"]

theorem textualCase  :
    ((words.drop 1).take 7 = ["בא", "לו", "אצל", "פר", "ושעיר", "הנשרפין", "קרען"]) ∧
    (steps2938.head? = some "tear") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["והוציא", "את", "אימוריהן", "נתנן", "במגיס", "והקטירן", "על", "גבי", "המזבח"]) ∧
    (steps2938.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BullAndGoatTorn
