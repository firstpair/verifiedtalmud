import VerifiedTalmud.Catalog
/-! 20a:1. The flag says whether he uses second-tithe money. Vowed but not fulfilled. -/
namespace Talmud.VowedButDoesNotFulfill
open Catalog

def words : List String := ["ואגלח", "ממעות", "מעשר", "שני", "מהו", "א\"ל", "נדור", "ואינו", "יוצא", "נזיר", "ואינו", "מגלח:"]

abbrev fulfilled3240 (titheMoney : Bool) : Bool := !titheMoney

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואגלח", "ממעות", "מעשר", "שני", "מהו"]) ∧
    (fulfilled3240 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["א\"ל", "נדור", "ואינו", "יוצא", "נזיר", "ואינו", "מגלח:"]) ∧
    (fulfilled3240 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowedButDoesNotFulfill
