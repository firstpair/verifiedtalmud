import VerifiedTalmud.Catalog
/-! 37b:4. Asked. Dying animal. -/
namespace Talmud.DyingAnimalFat
open Catalog

def words : List String := ["ואיבעית", "אימא", "א\"כ", "לימא", "חלב", "נבלה", "וטרפה", "חלב", "חלב", "למה", "לי", "זו", "היא", "שאין", "חלבה", "חלוק", "מבשרה", "ויש", "לך", "אחרת", "שחלבה", "חלוק", "מבשרה", "ואיזו", "זו", "מסוכנת"]

abbrev dying4930 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 4 = ["חלב", "חלב", "למה", "לי"]) ∧
    (dying4930 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["ואיזו", "זו", "מסוכנת"]) ∧
    (dying4930 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DyingAnimalFat
