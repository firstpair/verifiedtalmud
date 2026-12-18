import VerifiedTalmud.Catalog
/-! 55b:13. The flag says whether it is for the festival. No. -/
namespace Talmud.VesselsFromTheCraftsman
open Catalog

def words : List String := ["והתניא", "מביאין", "כלים", "מבית", "האומן", "כגון", "הכד", "מבית", "הכדר", "והכוס", "מבית", "הזגג", "אבל", "לא", "צמר", "מבית", "הצבע", "ולא", "כלים", "מבית", "האומן", "ואם", "אין", "לו", "מה", "יאכל", "נותן", "לו", "שכרו", "ומניחו", "אצלו", "ואם", "אינו", "מאמינו", "מניחן", "בבית", "הסמוך", "לו", "ואם", "חושש", "שמא", "יגנבו", "מביאן", "בצינעה", "בתוך", "ביתו"]

abbrev bring2972 (forFestival : Bool) : Bool := forFestival

theorem textualCase  :
    ((words.drop 1).take 8 = ["מביאין", "כלים", "מבית", "האומן", "כגון", "הכד", "מבית", "הכדר"]) ∧
    (bring2972 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["אבל", "לא", "צמר", "מבית", "הצבע"]) ∧
    (bring2972 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselsFromTheCraftsman
