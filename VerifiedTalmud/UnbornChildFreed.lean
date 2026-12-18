import VerifiedTalmud.Catalog
/-! 25a:19. The flag says whether she was pregnant. If she was pregnant. -/
namespace Talmud.UnbornChildFreed
open Catalog

def words : List String := ["מיתיבי", "האומר", "לשפחתו", "הרי", "את", "שפחה", "וולדך", "בן", "חורין", "אם", "היתה", "עוברה", "זכתה", "לו"]

abbrev free3041 (pregnant : Bool) : Bool := pregnant

theorem textualCase  :
    ((words.drop 1).take 8 = ["האומר", "לשפחתו", "הרי", "את", "שפחה", "וולדך", "בן", "חורין"]) ∧
    (free3041 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["אם", "היתה", "עוברה", "זכתה", "לו"]) ∧
    (free3041 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnbornChildFreed
