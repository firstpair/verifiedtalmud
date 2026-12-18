import VerifiedTalmud.Catalog
/-! 13b:8. The flag says whether she testifies about herself. All agree the child is of unknown paternity. -/
namespace Talmud.TestimonyAboutHerDaughter
open Catalog

def words : List String := ["בד\"א", "בעדות", "אשה", "בגופה", "אבל", "עדות", "אשה", "בבתה", "דברי", "הכל", "הולד", "שתוקי"]

abbrev believed3086 (aboutHerself : Bool) : Bool := aboutHerself

theorem textualCase  :
    ((words.drop 0).take 4 = ["בד\"א", "בעדות", "אשה", "בגופה"]) ∧
    (believed3086 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 8 = ["אבל", "עדות", "אשה", "בבתה", "דברי", "הכל", "הולד", "שתוקי"]) ∧
    (believed3086 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestimonyAboutHerDaughter
