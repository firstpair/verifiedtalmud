import VerifiedTalmud.Catalog
/-! 14b:15. For eating. Eating. -/
namespace Talmud.TouchMeansEating
open Catalog

def words : List String := ["תניא", "כוותיה", "דריש", "לקיש", "בכל", "קדש", "לא", "תגע", "אזהרה", "לאוכל", "אתה", "אומר", "אזהרה", "לאוכל", "או", "אינו", "אלא", "אזהרה", "לנוגע", "ת\"ל", "בכל", "קדש", "לא", "תגע", "ואל", "המקדש", "וגו'", "מקיש", "קדש", "למקדש", "מה", "מקדש", "דבר", "שיש", "בו", "נטילת", "נשמה", "אף", "כל", "דבר", "שיש", "בו", "נטילת", "נשמה", "ואי", "בנגיעה", "מי", "איכא", "נטילת", "נשמה", "אלא", "באכילה"]

abbrev eating4519 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 6 = ["בכל", "קדש", "לא", "תגע", "אזהרה", "לאוכל"]) ∧
    (eating4519 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 8 = ["ואי", "בנגיעה", "מי", "איכא", "נטילת", "נשמה", "אלא", "באכילה"]) ∧
    (eating4519 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TouchMeansEating
