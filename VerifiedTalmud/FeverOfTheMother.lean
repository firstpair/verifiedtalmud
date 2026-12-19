import VerifiedTalmud.Catalog
/-! 71b:9. The flag says whether the mother’s. His mother’s. -/
namespace Talmud.FeverOfTheMother
open Catalog

def words : List String := ["הכא", "במאי", "עסקינן", "כגון", "דזנתיה", "אישתא", "אישתא", "דמאן", "אילימא", "אישתא", "דידיה", "אי", "הכי", "כל", "שבעה", "בעי", "אלא", "דזנתיה", "אישתא", "דאימיה", "ואיבעית", "אימא", "ה\"מ", "היכא", "דלא", "מעוי", "אבל", "היכא", "דמעוי", "מחייא", "חיי"]

abbrev wait3726 (mothersFever : Bool) : Bool := mothersFever

theorem textualCase  :
    ((words.drop 6).take 2 = ["אישתא", "דמאן"]) ∧
    (wait3726 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["אלא", "דזנתיה", "אישתא", "דאימיה"]) ∧
    (wait3726 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FeverOfTheMother
