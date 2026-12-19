import VerifiedTalmud.Catalog
import VerifiedTalmud.FieldEntryAndOverhangingFruit
/-! 42a:1. Record lawful entry and eating the reachable overhanging produce in that order. Eating becomes possible without a right to enter. Changing the scope alters entry in both periods, while the year still controls eating. Check both rows against the model of Jerusalem Nedarim 4:6, whose first argument instead marks a general vow. -/
namespace Talmud.OverhangingFruitInBothTalmuds
open Catalog

def words : List String := ["מתני׳", "המודר", "הנאה", "מחבירו", "לפני", "שביעית", "אינו", "יורד", "לתוך", "שדהו", "ואינו", "אוכל", "מן", "הנוטות", "ובשביעית", "אינו", "יורד", "לתוך", "שדהו", "אבל", "אוכל", "הוא", "מן", "הנטיעות", "הנוטות", "נדר", "הימנו", "מאכל", "לפני", "שביעית", "יורד", "לתוך", "שדהו", "ואינו", "אוכל", "מן", "הפירות", "ובשביעית", "יורד", "ואוכל:"]

def rights (foodOnly seventh : Bool) := (foodOnly,seventh)

theorem textualCase (year : Bool) :
    ((words.drop 4).take 10 = ["לפני", "שביעית", "אינו", "יורד", "לתוך", "שדהו", "ואינו", "אוכל", "מן", "הנוטות"] ∧
     (words.drop 14).take 11 = ["ובשביעית", "אינו", "יורד", "לתוך", "שדהו", "אבל", "אוכל", "הוא", "מן", "הנטיעות", "הנוטות"]) ∧
    ((rights false year).1 = false ∧ (rights false year).2 = year) := by
  refine ⟨by decide, ?_⟩
  cases year <;> decide

theorem consequence (year : Bool) :
    ((words.drop 25).take 3 = ["נדר", "הימנו", "מאכל"] ∧
     (words.drop 37).take 3 = ["ובשביעית", "יורד", "ואוכל:"]) ∧
    ((rights true year).1 ≠ (rights false year).1 ∧ (rights true year).2 = (rights false year).2 ∧ rights true year = FieldEntryAndOverhangingFruit.permissions false year ∧ rights false year = FieldEntryAndOverhangingFruit.permissions true year) := by
  refine ⟨by decide, ?_⟩
  cases year <;> decide

end Talmud.OverhangingFruitInBothTalmuds
