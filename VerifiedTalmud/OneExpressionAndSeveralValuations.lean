import VerifiedTalmud.Catalog
/-! 4b:12–20. For a person otherwise within the fixed schedule, naming a vital organ is equivalent to naming the whole. A dying person and a dead person both fail the capacity condition. The passage thus questions the need for a separate exclusion of the dead. Distinguish the number covered from their individual monetary rates. The discussion puts one and many and both sexes on equal footing, reserving the explicit inclusion for a person who lacks ordinary market value. -/
namespace Talmud.OneExpressionAndSeveralValuations
open Catalog

def paragraph12 : List String := ["ד\"א", "בערכך", "ערך", "כולו", "הוא", "נותן", "ואינו", "נותן", "ערך", "דמי", "אברים", "והא", "אפיקתיה", "לערך", "סתם", "קרי", "ביה", "ערך", "בערכך"]
def paragraph13 : List String := ["יכול", "שאני", "מוציא", "דבר", "שהנשמה", "תלויה", "בו", "תלמוד", "לומר", "נפשות", "נפשות", "ולא", "את", "המת"]
def paragraph14 : List String := ["והא", "אפיקתיה", "קרי", "ביה", "נפש", "נפשות"]
def paragraph15 : List String := ["אוציא", "את", "המת", "ולא", "אוציא", "את", "הגוסס", "תלמוד", "לומר", "(ויקרא", "כז,", "ח)", "והעמיד", "והעריך"]
def paragraph16 : List String := ["אי", "הכי", "מת", "נמי", "תיפוק", "לי", "מוהעמיד", "והעריך", "הכי", "נמי", "ואלא", "נפש", "נפשות", "למה", "לי", "כדבעינן", "למימר", "קמן"]
def paragraph17 : List String := ["ד\"א", "נפשות", "אין", "לי", "אלא", "אחד", "שהעריך", "אחד", "אחד", "שהעריך", "מאה", "מנין", "ת\"ל", "נפשות"]
def paragraph18 : List String := ["ד\"א", "נפשות", "אין", "לי", "אלא", "איש", "שהעריך", "בין", "איש", "בין", "אשה", "אשה", "שהעריכה", "איש", "ואשה", "שהעריכה", "אשה", "מנין", "ת\"ל", "נפשות"]
def paragraph19 : List String := ["דבר", "אחר", "נפשות", "להביא", "מנוול", "ומוכה", "שחין", "והא", "אפיקתיה", "להנך"]
def paragraph20 : List String := ["הנך", "לא", "צריכי", "קרא", "מ\"ט", "כי", "שקול", "הוא", "ויבואו", "כולם", "כי", "איצטריך", "קרא", "למנוול", "ומוכה", "שחין", "הוא", "דאצטריך"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
inductive Target where
  | whole | vital | otherPart
  deriving DecidableEq
inductive State where
  | living | dying | dead
  deriving DecidableEq
def counts (t : Target) (s : State) := t != .otherPart && s == .living
def scope (persons : Nat) (_female _hasMarketPrice : Bool) := persons

theorem textualCase (t : Target) (s : State) :
    ((words.drop 2).take 9 = ["ערך", "כולו", "הוא", "נותן", "ואינו", "נותן", "ערך", "דמי", "אברים"] ∧
     (words.drop 22).take 4 = ["דבר", "שהנשמה", "תלויה", "בו"] ∧
     (words.drop 37).take 2 = ["נפש", "נפשות"] ∧
     (words.drop 39).take 7 = ["אוציא", "את", "המת", "ולא", "אוציא", "את", "הגוסס"] ∧
     (words.drop 51).take 2 = ["והעמיד", "והעריך"] ∧
     (words.drop 55).take 4 = ["מת", "נמי", "תיפוק", "לי"]) ∧
    (counts t s = true ↔ s = .living ∧ (t = .whole ∨ t = .vital)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (n : Nat) (female hasPrice : Bool) :
    ((words.drop 79).take 4 = ["אחד", "שהעריך", "מאה", "מנין"] ∧
     (words.drop 96).take 6 = ["אשה", "שהעריכה", "איש", "ואשה", "שהעריכה", "אשה"] ∧
     (words.drop 108).take 4 = ["להביא", "מנוול", "ומוכה", "שחין"] ∧
     (words.drop 120).take 5 = ["כי", "שקול", "הוא", "ויבואו", "כולם"] ∧
     (words.drop 125).take 6 = ["כי", "איצטריך", "קרא", "למנוול", "ומוכה", "שחין"]) ∧
    (scope 100 female false = 100 ∧ scope n female hasPrice = scope n (!female) false ∧ (scope n female false = scope 1 true true ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [scope]

end Talmud.OneExpressionAndSeveralValuations
