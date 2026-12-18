import VerifiedTalmud.Catalog
/-! 9b:14. Count the seeings. Retroactive impurity. -/
namespace Talmud.FirstSeeingSufficesItsTime
open Catalog

def words : List String := ["וכשהגיע", "זמנה", "לראות", "פעם", "ראשונה", "דיה", "שעתה", "שניה", "מטמאה", "מעת", "לעת", "ומפקידה", "לפקידה", "עברו", "עליה", "שלש", "עונות", "וראתה", "דיה", "שעתה"]

abbrev retroactive3022 (seeing : Nat) : Bool := seeing ≥ 2

theorem textualCase  :
    ((words.drop 0).take 7 = ["וכשהגיע", "זמנה", "לראות", "פעם", "ראשונה", "דיה", "שעתה"]) ∧
    (retroactive3022 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["שניה", "מטמאה", "מעת", "לעת"]) ∧
    (retroactive3022 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstSeeingSufficesItsTime
