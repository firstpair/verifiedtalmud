import VerifiedTalmud.Catalog
/-! 18a:5. The flag says whether started before Shabbat. Only enough to grind by day. -/
namespace Talmud.WaterToTheGardenAtNightfall
open Catalog

def words : List String := ["ת\"ר", "פותקין", "מים", "לגינה", "ע\"ש", "עם", "חשיכה", "ומתמלאת", "והולכת", "כל", "היום", "כולו", "ומניחין", "מוגמר", "תחת", "הכלים", "(ע\"ש)", "ומתגמרין", "והולכין", "כל", "היום", "כולו", "ומניחין", "גפרית", "תחת", "הכלים", "(ע\"ש", "עם", "חשיכה)", "ומתגפרין", "והולכין", "כל", "השבת", "כולה", "ומניחין", "קילור", "ע\"ג", "העין", "ואיספלנית", "על", "גבי", "מכה", "(ע\"ש", "עם", "חשיכה)", "ומתרפאת", "והולכת", "כל", "היום", "כולו", "אבל", "אין", "נותנין", "חטין", "לתוך", "הריחים", "של", "מים", "אלא", "בכדי", "שיטחנו", "מבעוד", "יום"]

abbrev permitted3109 (startedBefore : Bool) : Bool := startedBefore

theorem textualCase  :
    ((words.drop 1).take 11 = ["פותקין", "מים", "לגינה", "ע\"ש", "עם", "חשיכה", "ומתמלאת", "והולכת", "כל", "היום", "כולו"]) ∧
    (permitted3109 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 50).take 13 = ["אבל", "אין", "נותנין", "חטין", "לתוך", "הריחים", "של", "מים", "אלא", "בכדי", "שיטחנו", "מבעוד", "יום"]) ∧
    (permitted3109 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaterToTheGardenAtNightfall
