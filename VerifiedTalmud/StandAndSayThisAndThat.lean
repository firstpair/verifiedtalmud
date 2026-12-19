import VerifiedTalmud.Catalog
/-! 10a:1. Not. Enough. -/
namespace Talmud.StandAndSayThisAndThat
open Catalog

def words : List String := ["אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא", "אי", "נמי", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "הכא", "אלא", "כיון", "דמוקצה", "הוא", "בעומד", "ואומר", "זה", "וזה", "אני", "נוטל", "סגי", "אבל", "התם", "לא"]

abbrev enough5510 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא"]) ∧
    (enough5510 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["בעומד", "ואומר", "זה", "וזה", "אני", "נוטל", "סגי"]) ∧
    (enough5510 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StandAndSayThisAndThat
