import VerifiedTalmud.Catalog
/-! 108b:4. Asked. Asked. -/
namespace Talmud.WatchmanConfessionThief
open Catalog

def words : List String := ["תבעוהו", "בעלים", "לשומר", "ונשבע", "והוכר", "הגנב", "תבעו", "שומר", "והודה", "תבעוהו", "בעלים", "וכפר", "והביאו", "עדים", "מי", "נפטר", "הגנב", "בהודאת", "שומר", "או", "לא", "נפטר", "הגנב", "בהודאת", "שומר"]

abbrev asked5227 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["תבעוהו", "בעלים", "לשומר", "ונשבע", "והוכר", "הגנב"]) ∧
    (asked5227 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["מי", "נפטר", "הגנב", "בהודאת", "שומר"]) ∧
    (asked5227 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WatchmanConfessionThief
