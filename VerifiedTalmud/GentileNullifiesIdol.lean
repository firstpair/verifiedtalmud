import VerifiedTalmud.Catalog
/-! 42a:9. The flag says whether a Jew. Cannot. -/
namespace Talmud.GentileNullifiesIdol
open Catalog

def words : List String := ["איתיביה", "עובד", "כוכבים", "מבטל", "עבודת", "כוכבים", "שלו", "ושל", "חברו", "וישראל", "אינו", "מבטל", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "אמאי", "תיהוי", "כעבודת", "כוכבים", "שנשתברה", "מאליה"]

abbrev nullifies4635 (jew : Bool) : Bool := !jew

theorem textualCase  :
    ((words.drop 1).take 8 = ["עובד", "כוכבים", "מבטל", "עבודת", "כוכבים", "שלו", "ושל", "חברו"]) ∧
    (nullifies4635 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["וישראל", "אינו", "מבטל", "עבודת", "כוכבים", "של", "עובד", "כוכבים"]) ∧
    (nullifies4635 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileNullifiesIdol
