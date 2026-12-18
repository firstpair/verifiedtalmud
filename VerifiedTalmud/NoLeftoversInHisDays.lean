import VerifiedTalmud.Catalog
/-! 28b:1. For dessert. Never. -/
namespace Talmud.NoLeftoversInHisDays
open Catalog

def words : List String := ["בקינוח", "סעודה", "אמרו", "כל", "ימיו", "לא", "היה", "נותר", "בעזרה"]

abbrev leftover3347 (yohanan : Bool) : Bool := !yohanan

theorem textualCase  :
    ((words.drop 0).take 2 = ["בקינוח", "סעודה"]) ∧
    (leftover3347 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 7 = ["אמרו", "כל", "ימיו", "לא", "היה", "נותר", "בעזרה"]) ∧
    (leftover3347 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoLeftoversInHisDays
