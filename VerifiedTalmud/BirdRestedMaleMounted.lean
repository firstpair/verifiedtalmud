import VerifiedTalmud.Catalog
/-! 26b:1. The flag says whether bird. Invalid. -/
namespace Talmud.BirdRestedMaleMounted
open Catalog

def words : List String := ["הא", "לא", "דמיא", "אלא", "להא", "שכן", "עליה", "עוף", "כשירה", "עלה", "עליה", "זכר", "פסולה", "מ\"ט"]

abbrev valid5564 (bird : Bool) : Bool := bird

theorem textualCase  :
    ((words.drop 5).take 4 = ["שכן", "עליה", "עוף", "כשירה"]) ∧
    (valid5564 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["עלה", "עליה", "זכר", "פסולה"]) ∧
    (valid5564 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdRestedMaleMounted
