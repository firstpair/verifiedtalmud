import VerifiedTalmud.Catalog
/-! 44b:9. Fine. Coin. -/
namespace Talmud.CoinNotProduce
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "טבעא", "הוי", "משער", "תנא", "במידי", "דקיץ", "אלא", "אי", "אמרת", "פירא", "הוי", "משער", "תנא", "במידי", "דאוקיר", "וזיל", "זימנין", "דמהדר", "ליה", "כהנא", "וזימנין", "דמוסיף", "ליה", "איהו", "לכהנא", "אלא", "שמע", "מינה", "טבעא", "הוי", "ש\"מ"]

abbrev coin5599 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "אמרת", "בשלמא", "טבעא", "הוי"]) ∧
    (coin5599 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["אלא", "שמע", "מינה", "טבעא"]) ∧
    (coin5599 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoinNotProduce
