import VerifiedTalmud.Catalog
/-! 28b:19. The flag says whether he could perform it again that day. The whole day is its time. -/
namespace Talmud.RepeatableAllDayAddsToMitzva
open Catalog

def words : List String := ["והא", "הכא", "כיון", "דיהיב", "ליה", "מתנה", "מבכור", "עברה", "ליה", "לזמניה", "וקתני", "דעבר", "משום", "בל", "תוסיף", "לאו", "משום", "דאמרינן", "כיון", "דאילו", "מתרמי", "ליה", "בוכרא", "אחרינא", "הדר", "מזה", "מיניה", "כוליה", "יומא", "זמניה"]

abbrev transgresses2844 (couldRepeat : Bool) : Bool := couldRepeat

theorem textualCase  :
    ((words.drop 0).take 10 = ["והא", "הכא", "כיון", "דיהיב", "ליה", "מתנה", "מבכור", "עברה", "ליה", "לזמניה"]) ∧
    (transgresses2844 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 3 = ["כוליה", "יומא", "זמניה"]) ∧
    (transgresses2844 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepeatableAllDayAddsToMitzva
