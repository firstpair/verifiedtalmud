import VerifiedTalmud.Catalog
/-! 21a:4. Asked. A mitzva’s merit. -/
namespace Talmud.MeritOfAMitzva
open Catalog

def words : List String := ["ויש", "זכות", "תולה", "ג'", "שנים", "כו'", "זכות", "דמאי", "אילימא", "זכות", "דתורה", "הא", "אינה", "מצווה", "ועושה", "היא", "אלא", "זכות", "דמצוה"]

abbrev torahMerit3669 : Bool := false

theorem textualCase  :
    ((words.drop 6).take 2 = ["זכות", "דמאי"]) ∧
    (torahMerit3669 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["אלא", "זכות", "דמצוה"]) ∧
    (torahMerit3669 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeritOfAMitzva
