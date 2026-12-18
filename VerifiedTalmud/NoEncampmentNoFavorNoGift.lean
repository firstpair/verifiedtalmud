import VerifiedTalmud.Catalog
/-! 20a:4. Three readings. No undeserved gift. -/
namespace Talmud.NoEncampmentNoFavorNoGift
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "לא", "תחנם", "לא", "תתן", "להם", "חנייה", "בקרקע", "דבר", "אחר", "לא", "תחנם", "לא", "תתן", "להם", "חן", "דבר", "אחר", "לא", "תחנם", "לא", "תתן", "להם", "מתנת", "חנם"]

abbrev readings2616 : List String := ["encampment","favor","gift"]

theorem textualCase  :
    ((words.drop 3).take 7 = ["לא", "תחנם", "לא", "תתן", "להם", "חנייה", "בקרקע"]) ∧
    (readings2616.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 9 = ["דבר", "אחר", "לא", "תחנם", "לא", "תתן", "להם", "מתנת", "חנם"]) ∧
    (readings2616.getLast? = some "gift") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoEncampmentNoFavorNoGift
