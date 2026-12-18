import VerifiedTalmud.Catalog
/-! 7b:1. The flag says whether the barley was tithed. It ate. -/
namespace Talmud.TheDonkeyAndTheUntithedBarley
open Catalog

def words : List String := ["חבטינהו", "לא", "אכל", "נקרינהו", "לא", "אכל", "אמר", "להו", "דלמא", "לא", "מעשרן", "עשרינהו", "ואכל", "אמר", "ענייה", "זו", "הולכת", "לעשות", "רצון", "קונה", "ואתם", "מאכילין", "אותה", "טבלים"]

abbrev eats2459 (tithed : Bool) : Bool := tithed

theorem textualCase  :
    ((words.drop 0).take 6 = ["חבטינהו", "לא", "אכל", "נקרינהו", "לא", "אכל"]) ∧
    (eats2459 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 2 = ["עשרינהו", "ואכל"]) ∧
    (eats2459 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDonkeyAndTheUntithedBarley
