import VerifiedTalmud.Catalog
/-! 139b:10. The flag says whether the liquid is drinkable without filtering. Through cloths and an Egyptian basket. -/
namespace Talmud.StrainingWineInCloth
open Catalog

def words : List String := ["מתני׳", "נותנין", "מים", "ע\"ג", "השמרים", "בשביל", "שיצולו", "ומסננין", "את", "היין", "בסודרין", "ובכפיפה", "מצרית"]

abbrev permitted2572 (drinkable : Bool) : Bool := drinkable

theorem textualCase  :
    ((words.drop 1).take 6 = ["נותנין", "מים", "ע\"ג", "השמרים", "בשביל", "שיצולו"]) ∧
    (permitted2572 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ומסננין", "את", "היין", "בסודרין", "ובכפיפה", "מצרית"]) ∧
    (permitted2572 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrainingWineInCloth
