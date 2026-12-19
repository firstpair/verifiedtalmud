import VerifiedTalmud.Catalog
/-! 84a:5. Husband yes, levir no. Both and neither. -/
namespace Talmud.PermittedToHusbandsForbiddenToLevirs
open Catalog

def words : List String := ["מתני׳", "יש", "מותרות", "לבעליהן", "ואסורות", "ליבמיהן", "מותרות", "ליבמיהן", "ואסורות", "לבעליהן", "מותרות", "לאלו", "ולאלו", "ואסורות", "לאלו", "ולאלו"]

abbrev categories4585 : Nat := 4

theorem textualCase  :
    ((words.drop 1).take 5 = ["יש", "מותרות", "לבעליהן", "ואסורות", "ליבמיהן"]) ∧
    (categories4585 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["מותרות", "לאלו", "ולאלו", "ואסורות", "לאלו", "ולאלו"]) ∧
    (categories4585 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedToHusbandsForbiddenToLevirs
