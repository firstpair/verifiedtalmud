import VerifiedTalmud.Catalog
/-! 44a:9. In the widow and divorce cases assume a new husband. Test only the relational qualification in the verse. The distinction concerns the identity of the husband in these four cases. -/
namespace Talmud.NewToThisHusband
open Catalog

def words : List String := ["ואלו", "שאין", "זזין", "ממקומן", "בנה", "בית", "חדש", "וחנכו", "וכו'", "תנו", "רבנן", "(דברים", "כד,", "ה)", "אשה", "חדשה", "אין", "לי", "אלא", "אשה", "חדשה", "אלמנה", "וגרושה", "מנין", "תלמוד", "לומר", "אשה", "מכל", "מקום", "אם", "כן", "מה", "ת\"ל", "אשה", "חדשה", "מי", "שחדשה", "לו", "יצא", "מחזיר", "גרושתו", "שאין", "חדשה", "לו"]

inductive Marriage where | first | widow | divorcedElsewhere | remarriedSame deriving DecidableEq
abbrev newToHim (m : Marriage) := m ≠ .remarriedSame

theorem textualCase  :
    ((words.drop 21).take 8 = ["אלמנה", "וגרושה", "מנין", "תלמוד", "לומר", "אשה", "מכל", "מקום"]) ∧
    (newToHim .widow ∧ newToHim .divorcedElsewhere) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Marriage) :
    ((words.drop 35).take 9 = ["מי", "שחדשה", "לו", "יצא", "מחזיר", "גרושתו", "שאין", "חדשה", "לו"]) ∧
    (¬ newToHim m ↔ m = .remarriedSame) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.NewToThisHusband
