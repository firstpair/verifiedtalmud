import VerifiedTalmud.Catalog
/-! 39b:20. Compare the suggested return to unrestricted permission with the reading that requires intent to perform the mitzva. Under this reading the qualifying circumstances of levirate marriage must exist. Intent alone cannot remove the earlier prohibition. -/
namespace Talmud.RestoredPermissionAndLevirateIntent
open Catalog

def words : List String := ["נאסרה", "חזרה", "והותרה", "יכול", "תחזור", "להתירה", "הראשון", "ת\"ל", "יבמה", "יבא", "עליה", "למצוה"]

abbrev return158 (restored intent : Bool) := restored && intent

theorem textualCase (r i : Bool) :
    ((words.drop 0).take 7 = ["נאסרה", "חזרה", "והותרה", "יכול", "תחזור", "להתירה", "הראשון"]) ∧
    (return158 r i ≠ r ↔ r = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 8).take 4 = ["יבמה", "יבא", "עליה", "למצוה"]) ∧
    (return158 false i = false ∧ return158 true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RestoredPermissionAndLevirateIntent
