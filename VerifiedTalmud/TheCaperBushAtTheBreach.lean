import VerifiedTalmud.Catalog
/-! 150b:4. The anonymous man first intended to fence the breach. Remembering Shabbat intervened before he acted. The story gives no personal name. The aligned account assigns the closure to the bush and also describes its support of the household. Treat the growth as an event in this story, without inferring a general promise. -/
namespace Talmud.TheCaperBushAtTheBreach
open Catalog

def words : List String := ["אין", "מחשיכין:", "תנו", "רבנן", "מעשה", "בחסיד", "אחד", "שנפרצה", "לו", "פרץ", "בתוך", "שדהו", "ונמלך", "עליה", "לגודרה", "ונזכר", "ששבת", "הוא", "ונמנע", "אותו", "חסיד", "ולא", "גדרה", "ונעשה", "לו", "נס", "ועלתה", "בו", "צלף", "וממנה", "היתה", "פרנסתו", "ופרנסת", "אנשי", "ביתו"]

abbrev closed1733 (built bush : Bool) := built || bush
abbrev reversal1733 (planned built : Bool) := planned && !built

theorem textualCase (p : Bool) :
    ((words.drop 12).take 3 = ["ונמלך", "עליה", "לגודרה"] ∧
     (words.drop 15).take 8 = ["ונזכר", "ששבת", "הוא", "ונמנע", "אותו", "חסיד", "ולא", "גדרה"]) ∧
    (reversal1733 p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b c : Bool) :
    ((words.drop 26).take 3 = ["ועלתה", "בו", "צלף"] ∧
     (words.drop 29).take 6 = ["וממנה", "היתה", "פרנסתו", "ופרנסת", "אנשי", "ביתו"]) ∧
    (reversal1733 true b = true ∧ closed1733 b c = true ↔ b = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.TheCaperBushAtTheBreach
