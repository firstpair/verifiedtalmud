import VerifiedTalmud.Catalog
/-! 33a:11–12. For an otherwise repaired branch assume both initial rejection and invalidity when assembled. Compare a lasting rejection rule with the construction analogy. Disable lasting rejection for both sides. The analogy requires valid assembly. -/
namespace Talmud.TwoExplanationsForTheRepairedMyrtle
open Catalog

def paragraph11 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דמאן", "דפסיל", "סבר", "אמרינן", "יש", "דחוי", "אצל", "מצות", "ומאן", "דמכשיר", "סבר", "לא", "אמרינן", "יש", "דחוי", "אצל", "מצות"]
def paragraph12 : List String := ["לא", "דכ\"ע", "לא", "אמרינן", "יש", "דחוי", "אצל", "מצות", "והכא", "במילף", "לולב", "מסוכה", "קא", "מיפלגי", "מר", "סבר", "ילפינן", "לולב", "מסוכה", "ומר", "סבר", "לא", "ילפינן", "לולב", "מסוכה"]

def words : List String := paragraph11 ++ paragraph12
abbrev blocked (lasting analogy initiallyUnfit madeUnfit : Bool) := (lasting && initiallyUnfit) || (analogy && madeUnfit)

theorem textualCase (r : Bool) :
    ((words.drop 8).take 4 = ["יש", "דחוי", "אצל", "מצות"] ∧
     (words.drop 30).take 5 = ["במילף", "לולב", "מסוכה", "קא", "מיפלגי"]) ∧
    (blocked r false true true = blocked false r true true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i m : Bool) :
    ((words.drop 21).take 8 = ["לא", "דכ\"ע", "לא", "אמרינן", "יש", "דחוי", "אצל", "מצות"] ∧
     (words.drop 35).take 11 = ["מר", "סבר", "ילפינן", "לולב", "מסוכה", "ומר", "סבר", "לא", "ילפינן", "לולב", "מסוכה"]) ∧
    (blocked false true i m ≠ blocked false false i m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases m <;> decide

end Talmud.TwoExplanationsForTheRepairedMyrtle
