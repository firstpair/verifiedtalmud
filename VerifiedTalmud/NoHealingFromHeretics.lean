import VerifiedTalmud.Catalog
/-! 27b:5. The flag says whether the healer is a heretic. No. -/
namespace Talmud.NoHealingFromHeretics
open Catalog

def words : List String := ["מיתיבי", "לא", "ישא", "ויתן", "אדם", "עם", "המינין", "ואין", "מתרפאין", "מהן", "אפילו", "לחיי", "שעה"]

abbrev treated2657 (heretic : Bool) : Bool := !heretic

theorem textualCase  :
    ((words.drop 1).take 6 = ["לא", "ישא", "ויתן", "אדם", "עם", "המינין"]) ∧
    (treated2657 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ואין", "מתרפאין", "מהן", "אפילו", "לחיי", "שעה"]) ∧
    (treated2657 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoHealingFromHeretics
