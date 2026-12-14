import VerifiedTalmud.Catalog
/-! 17a:10–11. The first flag says the one who vowed is wealthy, the second that the one valuated is wealthy. The vower’s means decide; the valuated person’s means make no difference. The first flag says the one who vowed is wealthy, the second that the leper is wealthy. Here it is the leper’s means that decide, not the vower’s. The mishna names no one. -/
namespace Talmud.ValuationByTheVowerOfferingByTheLeper
open Catalog

def paragraph10 : List String := ["השג", "יד", "בנודר", "כיצד", "עני", "שהעריך", "את", "העשיר", "נותן", "ערך", "עני", "ועשיר", "שהעריך", "את", "העני", "נותן", "ערך", "עשיר"]
def paragraph11 : List String := ["אבל", "בקרבנות", "אינו", "כן", "הרי", "שאמר", "קרבנו", "של", "מצורע", "זה", "עלי", "היה", "מצורע", "עני", "מביא", "קרבן", "עני", "עשיר", "מביא", "קרבן", "עשיר"]

def words : List String := paragraph10 ++ paragraph11
abbrev paysWealthyValuation (vowerWealthy valuedWealthy : Bool) := vowerWealthy
abbrev bringsWealthyOffering (vowerWealthy leperWealthy : Bool) := leperWealthy

theorem textualCase (v x : Bool) :
    ((words.drop 4).take 7 = ["עני", "שהעריך", "את", "העשיר", "נותן", "ערך", "עני"]) ∧
    (paysWealthyValuation v true = paysWealthyValuation v false ∧ (paysWealthyValuation v x = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases x <;> decide

theorem consequence (v l : Bool) :
    ((words.drop 29).take 6 = ["היה", "מצורע", "עני", "מביא", "קרבן", "עני"]) ∧
    (bringsWealthyOffering true l = bringsWealthyOffering false l ∧ (bringsWealthyOffering v l = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases l <;> decide

end Talmud.ValuationByTheVowerOfferingByTheLeper
