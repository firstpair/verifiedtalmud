import VerifiedTalmud.Catalog
/-! 94b:1. The first coordinate records the authority named in the report. The second coordinate records the transmitter’s own assent. The aligned explanation identifies him as Shmuel, whose name is absent from this Hebrew paragraph. -/
namespace Talmud.ReportingAndEndorsingShimonBenElazar
open Catalog

def words : List String := ["אמרו", "הלכה", "כרבי", "שמעון", "בן", "אלעזר", "וליה", "לא", "סבירא", "ליה"]

abbrev position := (some «rabbi-shimon-b-elazar», false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 2).take 4 = ["כרבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 6 = ["אמרו", "הלכה", "כרבי", "שמעון", "בן", "אלעזר"]) ∧
    (position.1 = some «rabbi-shimon-b-elazar») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 6).take 4 = ["וליה", "לא", "סבירא", "ליה"]) ∧
    (position.1.isSome = true ∧ position.2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReportingAndEndorsingShimonBenElazar
