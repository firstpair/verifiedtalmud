import VerifiedTalmud.Catalog
/-! 17b:4–9. The heirs compared are son and daughter. Distinguish the ordinary Hebrew servant, maidservant, pierced servant and servant sold to a gentile. Count designation unconditionally. Count the field only if the argument from the absence of levirate marriage when a son exists is available. Compare with the brother’s one example. -/
namespace Talmud.WhyTheFieldIsNotIndependentEvidence
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "עבד", "עברי", "עובד", "את", "הבן", "ואינו", "עובד", "את", "הבת", "אמה", "עבריה", "אינה", "עובדת", "לא", "את", "הבן", "ולא", "את", "הבת", "הנרצע", "והנמכר", "לעובד", "כוכבים", "אינו", "עובד", "לא", "את", "הבן", "ולא", "את", "הבת", "אמר", "מר", "עבד", "עברי", "עובד", "את", "הבן", "ואינו", "עובד", "את", "הבת", "מנהני", "מילי"]
def paragraph5 : List String := ["דתנו", "רבנן", "(דברים", "טו,", "יב)", "ועבדך", "שש", "שנים", "לך", "ולא", "ליורש", "אתה", "אומר", "לך", "ולא", "ליורש", "או", "אינו", "אלא", "לך", "ולא", "לבן", "כשהוא", "אומר", "(שמות", "כא,", "ב)", "שש", "שנים", "יעבד", "הרי", "לבן", "אמור", "הא", "מה", "אני", "מקיים", "ועבדך", "שש", "שנים", "לך", "ולא", "ליורש"]
def paragraph6 : List String := ["מה", "ראית", "לרבות", "את", "הבן", "ולהוציא", "את", "האח", "מרבה", "אני", "את", "הבן", "שכן", "קם", "תחת", "אביו", "ליעדה", "ולשדה", "אחוזה"]
def paragraph7 : List String := ["אדרבה", "מרבה", "אני", "את", "האח", "שכן", "קם", "תחת", "אחיו", "ליבום", "כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן", "הא", "יש", "בן", "אין", "יבום"]
def paragraph8 : List String := ["אלא", "טעמא", "דאיכא", "הא", "פירכא", "הא", "לאו", "הכי", "אח", "עדיף", "ותיפוק", "לי", "דהכא", "תרתי", "והכא", "חדא"]
def paragraph9 : List String := ["שדה", "אחוזה", "נמי", "מהאי", "פירכא", "הוא", "דקא", "נפקא", "ליה", "לתנא", "כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
inductive Servant where | ordinary | maid | pierced | soldToGentile deriving DecidableEq
abbrev serves (s : Servant) (son : Bool) := s == .ordinary && son
abbrev sonCases (useLevirateArgument : Bool) : Nat := 1 + if useLevirateArgument then 1 else 0

theorem textualCase (s : Servant) (b : Bool) :
    ((words.drop 2).take 9 = ["עבד", "עברי", "עובד", "את", "הבן", "ואינו", "עובד", "את", "הבת"] ∧
     (words.drop 11).take 10 = ["אמה", "עבריה", "אינה", "עובדת", "לא", "את", "הבן", "ולא", "את", "הבת"] ∧
     (words.drop 21).take 4 = ["הנרצע", "והנמכר", "לעובד", "כוכבים"] ∧
     (words.drop 73).take 6 = ["שש", "שנים", "יעבד", "הרי", "לבן", "אמור"]) ∧
    (serves s b = true ↔ s = .ordinary ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (h : Bool) :
    ((words.drop 97).take 11 = ["מרבה", "אני", "את", "הבן", "שכן", "קם", "תחת", "אביו", "ליעדה", "ולשדה", "אחוזה"] ∧
     (words.drop 125).take 5 = ["הא", "יש", "בן", "אין", "יבום"] ∧
     (words.drop 142).take 4 = ["דהכא", "תרתי", "והכא", "חדא"] ∧
     (words.drop 146).take 10 = ["שדה", "אחוזה", "נמי", "מהאי", "פירכא", "הוא", "דקא", "נפקא", "ליה", "לתנא"]) ∧
    (sonCases h > 1 ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhyTheFieldIsNotIndependentEvidence
