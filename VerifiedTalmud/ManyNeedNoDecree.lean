import VerifiedTalmud.Catalog
/-! 79a:3. The flag says whether many. Not needed. -/
namespace Talmud.ManyNeedNoDecree
open Catalog

def words : List String := ["ורבנן", "הוא", "דגזרו", "בהו", "דילמא", "חייס", "עלייהו", "ולא", "מבטיל", "ליה", "וכיון", "דאיכא", "ריבויא", "לא", "צריך"]

abbrev decree3896 (many : Bool) : Bool := !many

theorem textualCase  :
    ((words.drop 0).take 7 = ["ורבנן", "הוא", "דגזרו", "בהו", "דילמא", "חייס", "עלייהו"]) ∧
    (decree3896 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["וכיון", "דאיכא", "ריבויא", "לא", "צריך"]) ∧
    (decree3896 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManyNeedNoDecree
