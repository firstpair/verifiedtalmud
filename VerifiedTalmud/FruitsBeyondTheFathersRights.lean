import VerifiedTalmud.Catalog
/-! 65b:15. Restrict the prior Mishnah to finds, earnings and lifetime income from property. Compare the two roles at their respective stages. Fruits denote income from the property, leaving title to the principal outside the comparison. -/
namespace Talmud.FruitsBeyondTheFathersRights
open Catalog

def words : List String := ["גמ׳", "מאי", "קא", "משמע", "לן", "תנינא", "האב", "זכאי", "בבתו", "בקידושיה", "בכסף", "בשטר", "ובביאה", "זכאי", "במציאתה", "ובמעשה", "ידיה", "ובהפרת", "נדריה", "מקבל", "את", "גיטה", "ואינו", "אוכל", "פירות", "בחייה", "נישאת", "יתר", "עליו", "הבעל", "שהוא", "אוכל", "פירות", "בחייה"]

inductive Benefit where | finds | earnings | fruits deriving DecidableEq
open Benefit
abbrev entitled (husband : Bool) (b : Benefit) := b ≠ fruits ∨ husband = true

theorem textualCase (b : Benefit) :
    ((words.drop 13).take 4 = ["זכאי", "במציאתה", "ובמעשה", "ידיה"] ∧
     (words.drop 22).take 4 = ["ואינו", "אוכל", "פירות", "בחייה"]) ∧
    (entitled false b ↔ b = finds ∨ b = earnings) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Benefit) :
    ((words.drop 26).take 8 = ["נישאת", "יתר", "עליו", "הבעל", "שהוא", "אוכל", "פירות", "בחייה"]) ∧
    ((entitled true b ∧ ¬ entitled false b) ↔ b = fruits) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FruitsBeyondTheFathersRights
