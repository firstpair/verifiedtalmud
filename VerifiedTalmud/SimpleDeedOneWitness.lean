import VerifiedTalmud.Catalog
/-! 165a:10. Invalid. Obvious. -/
namespace Talmud.SimpleDeedOneWitness
open Catalog

def words : List String := ["[פשוט", "שכתוב", "בו", "עד", "אחד", "כו']:", "בשלמא", "מקושר", "שכתוב", "בו", "שני", "עדים", "פסול", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "ובעלמא", "כשר", "הכא", "נמי", "כשר", "קמ\"ל", "דפסול", "אלא", "פשוט", "שכתוב", "בו", "עד", "אחד", "פשיטא"]

abbrev invalid4880 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 6 = ["מקושר", "שכתוב", "בו", "שני", "עדים", "פסול"]) ∧
    (invalid4880 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 7 = ["אלא", "פשוט", "שכתוב", "בו", "עד", "אחד", "פשיטא"]) ∧
    (invalid4880 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SimpleDeedOneWitness
