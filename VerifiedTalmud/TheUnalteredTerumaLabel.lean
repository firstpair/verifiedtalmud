import VerifiedTalmud.Catalog
/-! 115b:7. On the first view removal always prompts erasure. Start with a marked vessel and exclude both exceptions suggested below. Rabbi Yosei allows forgetfulness or deliberate retention of a protective label. Either leaves an inscription after replacement of the contents. -/
namespace Talmud.TheUnalteredTerumaLabel
open Catalog

def words : List String := ["אלא", "דכולי", "עלמא", "חיישינן", "שמא", "פינן", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "אם", "איתא", "דפינהו", "מיכפר", "הוה", "כפר", "ואידך", "אימר", "אישתלויי", "אישתלי", "אי", "נמי", "לפנחיא", "שבקיה:"]

abbrev retained329 (moved forgot protect : Bool) := !moved || forgot || protect

theorem textualCase (m : Bool) :
    ((words.drop 11).take 6 = ["אם", "איתא", "דפינהו", "מיכפר", "הוה", "כפר"]) ∧
    (retained329 m false false = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f p : Bool) :
    ((words.drop 18).take 7 = ["אימר", "אישתלויי", "אישתלי", "אי", "נמי", "לפנחיא", "שבקיה:"]) ∧
    (retained329 true f p = true ↔ f = true ∨ p = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.TheUnalteredTerumaLabel
