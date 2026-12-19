import VerifiedTalmud.Catalog
/-! 28b:8. The flag says whether father. Not. -/
namespace Talmud.FatherVowsSonNazirite
open Catalog

def words : List String := ["מתני׳", "האיש", "מדיר", "את", "בנו", "בנזיר", "ואין", "האשה", "מדרת", "את", "בנה", "בנזיר", "כיצד", "גילח", "או", "שגילחוהו", "קרוביו", "מיחה", "או", "שמיחו", "קרוביו"]

abbrev vows5683 (father : Bool) : Bool := father

theorem textualCase  :
    ((words.drop 1).take 5 = ["האיש", "מדיר", "את", "בנו", "בנזיר"]) ∧
    (vows5683 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["ואין", "האשה", "מדרת", "את", "בנה", "בנזיר"]) ∧
    (vows5683 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherVowsSonNazirite
