import VerifiedTalmud.Catalog
/-! 46b:2. Betrothal. Not in her life. -/
namespace Talmud.FatherRightsInDaughter
open Catalog

def words : List String := ["מתני׳", "האב", "זכאי", "בבתו", "בקידושיה", "בכסף", "בשטר", "ובביאה", "זכאי", "במציאתה", "ובמעשה", "ידיה", "ובהפרת", "נדריה", "ומקבל", "את", "גיטה", "ואינו", "אוכל", "פירות", "בחייה"]

abbrev eatsFruits5245 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 7 = ["האב", "זכאי", "בבתו", "בקידושיה", "בכסף", "בשטר", "ובביאה"]) ∧
    (eatsFruits5245 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["ואינו", "אוכל", "פירות", "בחייה"]) ∧
    (eatsFruits5245 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherRightsInDaughter
