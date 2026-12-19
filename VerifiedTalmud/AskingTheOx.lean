import VerifiedTalmud.Catalog
/-! 37a:20. They ask. He answers. -/
namespace Talmud.AskingTheOx
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "ואינו", "מועד", "קתני", "שיולי", "הוא", "דקא", "משיילי", "[ליה]", "והוא", "נמי", "קמהדר", "להו", "אלא", "אי", "אמרת", "אינו", "מועד", "קתני", "אגמורי", "הוא", "דקא", "מגמרי", "ליה", "ותו", "איהו", "מאי", "קא", "מהדר", "להו"]

abbrev answer4009 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 5 = ["שיולי", "הוא", "דקא", "משיילי", "[ליה]"]) ∧
    (answer4009 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["והוא", "נמי", "קמהדר", "להו"]) ∧
    (answer4009 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AskingTheOx
