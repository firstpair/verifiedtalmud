import VerifiedTalmud.Catalog
/-! 90b:7–10. For the listed quadruped offerings and the separate meal offering, test the proposed requirement of accompanying libations. Being offered on the altar is insufficient. Use the young bull analogy to require a type also brought voluntarily. The pilgrimage burnt and peace offerings pass this type test even when obligatory. The festival sin offering fails it. -/
namespace Talmud.FestivalLibationsAndTheBullAnalogy
open Catalog

def paragraph7 : List String := ["(במדבר", "טו,", "ג)", "ועשיתם", "אשה", "לה'", "יכול", "כל", "העולה", "לאישים", "יהא", "טעון", "נסכים", "אפילו", "מנחה", "תלמוד", "לומר", "(במדבר", "טו,", "ג)", "עולה", "שלמים", "מנין", "תלמוד", "לומר", "זבח", "תודה", "מנין", "תלמוד", "לאמר", "או", "זבח"]
def paragraph8 : List String := ["יכול", "שאני", "מרבה", "אף", "בכור", "ומעשר", "ופסח", "וחטאת", "ואשם", "תלמוד", "לומר", "(במדבר", "טו,", "ג)", "לפלא", "נדר", "או", "בנדבה", "בא", "בנדר", "ונדבה", "טעון", "נסכים", "שאינו", "בא", "בנדר", "ונדבה", "אין", "טעון", "נסכים"]
def paragraph9 : List String := ["משמע", "להוציא", "את", "אלו", "אוציא", "את", "חובות", "הבאות", "מחמת", "הרגל", "ברגל", "ומאי", "נינהו", "עולות", "ראייה", "ושלמי", "חגיגה", "תלמוד", "לאמר", "(במדבר", "טו,", "ג)", "או", "במועדיכם", "כל", "הבא", "במועדיכם", "טעון", "נסכים"]
def paragraph10 : List String := ["משמע", "להביא", "את", "אלו", "אביא", "שעירי", "חטאת", "הואיל", "ובאין", "חובה", "ברגל", "תלמוד", "לומר", "(במדבר", "טו,", "ח)", "וכי", "תעשה", "בן", "בקר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def context90bp11 : List String := ["בן", "בקר", "בכלל", "היה", "ולמה", "יצא", "להקיש", "אליו", "מה", "בן", "בקר", "מיוחד", "בא", "בנדר", "ונדבה", "אף", "כל", "בא", "בנדר", "ונדבה"]
inductive Kind where
  | meal | burnt | peace | thanks | firstborn | tithe | paschal | sin | guilt
  deriving DecidableEq
def vowClass (k : Kind) := k == .burnt || k == .peace || k == .thanks
def required (k : Kind) (voluntary festival : Bool) := vowClass k && (voluntary || festival)

theorem textualCase (k : Kind) :
    ((words.drop 13).take 2 = ["אפילו", "מנחה"] ∧
     (words.drop 20).take 12 = ["עולה", "שלמים", "מנין", "תלמוד", "לומר", "זבח", "תודה", "מנין", "תלמוד", "לאמר", "או", "זבח"] ∧
     (words.drop 35).take 6 = ["אף", "בכור", "ומעשר", "ופסח", "וחטאת", "ואשם"] ∧
     (words.drop 50).take 5 = ["בא", "בנדר", "ונדבה", "טעון", "נסכים"]) ∧
    (required k true false = true ↔ k = .burnt ∨ k = .peace ∨ k = .thanks) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (festival : Bool) :
    ((words.drop 75).take 4 = ["עולות", "ראייה", "ושלמי", "חגיגה"] ∧
     (words.drop 84).take 2 = ["או", "במועדיכם"] ∧
     (words.drop 95).take 3 = ["אביא", "שעירי", "חטאת"] ∧
     (words.drop 107).take 4 = ["וכי", "תעשה", "בן", "בקר"]) ∧
    (((context90bp11.drop 8).take 12 = ["מה", "בן", "בקר", "מיוחד", "בא", "בנדר", "ונדבה", "אף", "כל", "בא", "בנדר", "ונדבה"]) ∧ ((required .burnt false festival && required .peace false festival) = festival ∧ required .sin false festival = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases festival <;> decide

end Talmud.FestivalLibationsAndTheBullAnalogy
