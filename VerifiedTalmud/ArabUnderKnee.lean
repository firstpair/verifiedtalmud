import VerifiedTalmud.Catalog
/-! 74a:1. Rode under. No. -/
namespace Talmud.ArabUnderKnee
open Catalog

def words : List String := ["וגנו", "אפרקיד", "והוה", "זקיפא", "ברכיה", "דחד", "מינייהו", "ועייל", "טייעא", "תותי", "ברכיה", "כי", "רכיב", "גמלא", "וזקיפא", "רומחיה", "ולא", "נגע", "ביה", "פסקי", "חדא", "קרנא", "דתכלתא", "דחד", "מינייהו", "ולא", "הוה", "מסתגי", "לן", "אמר", "לי", "דלמא", "שקלת", "מידי", "מינייהו", "אהדריה", "דגמירי", "דמאן", "דשקיל", "מידי", "מינייהו", "לא", "מסתגי", "ליה", "אזלי", "אהדרתיה", "והדר", "מסתגי", "לן"]

abbrev touched5595 : Bool := false

theorem textualCase  :
    ((words.drop 7).take 7 = ["ועייל", "טייעא", "תותי", "ברכיה", "כי", "רכיב", "גמלא"]) ∧
    (touched5595 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["וזקיפא", "רומחיה", "ולא", "נגע", "ביה"]) ∧
    (touched5595 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArabUnderKnee
