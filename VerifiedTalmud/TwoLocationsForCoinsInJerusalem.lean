import VerifiedTalmud.Catalog
/-! 7a:8. In either season the dominant use of second-tithe money for animals determines the classification. Coins found on the Temple Mount are ordinary even on a Festival. True denotes the merchants and false the Mount. -/
namespace Talmud.TwoLocationsForCoinsInJerusalem
open Catalog

def words : List String := ["מי", "לא", "תנן", "מעות", "שנמצאו", "לפני", "סוחרי", "בהמה", "לעולם", "מעשר", "בהר", "הבית", "חולין"]

abbrev tithe769 (byMerchants _festival : Bool) := byMerchants

theorem textualCase (f : Bool) :
    ((words.drop 3).take 7 = ["מעות", "שנמצאו", "לפני", "סוחרי", "בהמה", "לעולם", "מעשר"]) ∧
    (tithe769 true f = true ∧ tithe769 true f = tithe769 true (!f)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (x y f g : Bool) :
    ((words.drop 10).take 3 = ["בהר", "הבית", "חולין"]) ∧
    (tithe769 x f ≠ tithe769 y g ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> cases f <;> cases g <;> decide

end Talmud.TwoLocationsForCoinsInJerusalem
