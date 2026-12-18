import VerifiedTalmud.Catalog
/-! 9a:1. The flag says whether written in our script. In their script. -/
namespace Talmud.OurScriptTheirScript
open Catalog

def words : List String := ["כאן", "בגופן", "שלנו", "כאן", "בגופן", "שלהן"]

abbrev sacred2965 (hebrewLetters : Bool) : Bool := hebrewLetters

theorem textualCase  :
    ((words.drop 0).take 3 = ["כאן", "בגופן", "שלנו"]) ∧
    (sacred2965 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["כאן", "בגופן", "שלהן"]) ∧
    (sacred2965 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OurScriptTheirScript
