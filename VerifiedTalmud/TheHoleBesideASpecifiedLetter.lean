import VerifiedTalmud.Catalog
/-! 27b:11. Restrict the test to the proffered hole and its location in the document. Other decisive marks are outside this example. A description such as tall or short supplies no decisive identifying evidence in this comparison. -/
namespace Talmud.TheHoleBesideASpecifiedLetter
open Catalog

def words : List String := ["ואפי'", "שהה", "ויש", "בו", "סימנין", "מעידים", "עליו", "דאמרי", "נקב", "יש", "בו", "בצד", "אות", "פלונית", "ואין", "מעידין", "על", "סימני", "הגוף", "דאמרי", "ארוך", "וגוץ"]

abbrev identified (hole specifiedLetter _generalBuild : Bool) := hole && specifiedLetter

theorem textualCase (h l : Bool) :
    ((words.drop 0).take 7 = ["ואפי'", "שהה", "ויש", "בו", "סימנין", "מעידים", "עליו"] ∧
     (words.drop 8).take 6 = ["נקב", "יש", "בו", "בצד", "אות", "פלונית"]) ∧
    (identified h l false = true ↔ h = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (h l : Bool) :
    ((words.drop 14).take 8 = ["ואין", "מעידין", "על", "סימני", "הגוף", "דאמרי", "ארוך", "וגוץ"]) ∧
    (identified h l true = identified h l false ∧ identified false l true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

end Talmud.TheHoleBesideASpecifiedLetter
