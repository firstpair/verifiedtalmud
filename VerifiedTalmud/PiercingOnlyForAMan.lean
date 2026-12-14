import VerifiedTalmud.Catalog
/-! 15a:18. The verse speaks of one pierced shortly before the Jubilee: the Jubilee releases him; the first flag marks piercing, the second the coming Jubilee. “Man” marks a rule applying to men and not women: piercing. The speaker, Rava bar Sheila, has no catalog entry and is not named. -/
namespace Talmud.PiercingOnlyForAMan
open Catalog

def words : List String := ["אי", "במכרוהו", "ב\"ד", "הרי", "כבר", "אמור", "הא", "אין", "הכתוב", "מדבר", "אלא", "בנרצע", "שתים", "ושלש", "שנים", "לפני", "היובל", "שהיובל", "מוציאו", "מאי", "משמע", "אמר", "רבא", "בר", "שילא", "אמר", "קרא", "איש", "איזהו", "דבר", "שנוהג", "באיש", "ואין", "נוהג", "באשה", "הוי", "אומר", "זו", "רציעה"]

abbrev freedByJubilee (pierced beforeJubilee : Bool) := beforeJubilee
abbrev pierceable (isMan refusesToLeave : Bool) := isMan && refusesToLeave

theorem textualCase (p : Bool) :
    ((words.drop 17).take 2 = ["שהיובל", "מוציאו"]) ∧
    (freedByJubilee p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    ((words.drop 28).take 7 = ["איזהו", "דבר", "שנוהג", "באיש", "ואין", "נוהג", "באשה"]) ∧
    (pierceable false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PiercingOnlyForAMan
