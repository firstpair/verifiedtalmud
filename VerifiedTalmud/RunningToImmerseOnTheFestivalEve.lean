import VerifiedTalmud.Catalog
/-! 19a:5–7. The flags mark that the person runs to immerse and that the reasoning follows the first master, for whom running shows awareness; the second master attributes running to his work. The flags mark that he came to ask whether less than a lentil-bulk defiles and that the reasoning follows the first master: whoever does not know that, does not know about sunset either. -/
namespace Talmud.RunningToImmerseOnTheFestivalEve
open Catalog

def paragraph5 : List String := ["מר", "סבר", "האי", "דקא", "רהיט", "ואזיל", "מידע", "ידע", "דבעי", "הערב", "שמש"]
def paragraph6 : List String := ["ומר", "סבר", "מחמת", "מלאכתו", "הוא", "דקרהיט"]
def paragraph7 : List String := ["ואמינא", "להו", "אנא", "במחשבתו", "נכרת", "מתוך", "מעשיו", "דכולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "כגון", "דאיטמי", "בפחות", "מכעדשה", "ואתא", "לקמיה", "דרבנן", "לשיולי", "בפחות", "מכעדשה", "איטמי", "אי", "לא", "מר", "סבר", "מדהא", "לא", "גמיר", "הערב", "שמש", "נמי", "לא", "גמיר", "ומר", "סבר", "הא", "הוא", "דלא", "גמיר", "הא", "הערב", "שמש", "גמיר:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev knowsSunset (runs firstMaster : Bool) : Bool := runs && firstMaster
abbrev ignorant (askedAboutLentil firstMaster : Bool) : Bool := askedAboutLentil && firstMaster

theorem textualCase (r f : Bool) :
    ((words.drop 6).take 5 = ["מידע", "ידע", "דבעי", "הערב", "שמש"]) ∧
    (knowsSunset r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (a f : Bool) :
    ((words.drop 32).take 2 = ["בפחות", "מכעדשה"]) ∧
    (ignorant a f = true ↔ a = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

end Talmud.RunningToImmerseOnTheFestivalEve
