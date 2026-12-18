import VerifiedTalmud.Catalog
/-! 50b:1. The flag says whether it is a burned bull. Cut, not flayed. -/
namespace Talmud.CutNotFlayed
open Catalog

def words : List String := ["ונאמר", "להלן", "עור", "ובשר", "ופרש", "מה", "להלן", "ע\"י", "ניתוח", "שלא", "בהפשט", "אף", "כאן", "ע\"י", "ניתוח", "שלא", "בהפשט."]

abbrev flayed3127 (burnedBull : Bool) : Bool := !burnedBull

theorem textualCase  :
    ((words.drop 0).take 5 = ["ונאמר", "להלן", "עור", "ובשר", "ופרש"]) ∧
    (flayed3127 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["מה", "להלן", "ע\"י", "ניתוח", "שלא", "בהפשט"]) ∧
    (flayed3127 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CutNotFlayed
