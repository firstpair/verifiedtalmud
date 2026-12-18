import VerifiedTalmud.Catalog
/-! 56b:14. Places: inner sanctum and sanctuary. As inside, so in the Sanctuary. -/
namespace Talmud.SprinkledInTheSanctuary
open Catalog

def words : List String := ["והזה", "ממנו", "על", "הפרוכת", "כנגד", "ארון", "מבחוץ", "תנו", "רבנן", "(ויקרא", "טז,", "טז)", "וכן", "יעשה", "לאהל", "מועד", "מה", "תלמוד", "לומר", "כשם", "שמזה", "לפני", "לפנים", "כך", "מזה", "בהיכל"]

abbrev sprinkles2976 (place : String) : Bool := place == "inner" || place == "sanctuary"

theorem textualCase  :
    ((words.drop 0).take 7 = ["והזה", "ממנו", "על", "הפרוכת", "כנגד", "ארון", "מבחוץ"]) ∧
    (sprinkles2976 "sanctuary" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["כשם", "שמזה", "לפני", "לפנים", "כך", "מזה", "בהיכל"]) ∧
    (sprinkles2976 "inner" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinkledInTheSanctuary
