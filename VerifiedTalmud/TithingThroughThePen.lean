import VerifiedTalmud.Catalog
/-! 60a:1. The flag says whether the animals go through the pen. Bring all into the pen and take the tenth. -/
namespace Talmud.TithingThroughThePen
open Catalog

def words : List String := ["לא", "יאמר", "אברור", "עשרה", "ואטול", "מהן", "אחד", "והשאר", "פטורים", "אלא", "כונסן", "לדיר", "ומוציא", "עשרה", "ונוטל", "מהן", "אחד", "והשאר", "מצטרפין", "לגורן", "אחר"]

abbrev tithe2624 (inPen : Bool) : Bool := inPen

theorem textualCase  :
    ((words.drop 0).take 9 = ["לא", "יאמר", "אברור", "עשרה", "ואטול", "מהן", "אחד", "והשאר", "פטורים"]) ∧
    (tithe2624 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["אלא", "כונסן", "לדיר", "ומוציא", "עשרה", "ונוטל", "מהן", "אחד"]) ∧
    (tithe2624 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TithingThroughThePen
