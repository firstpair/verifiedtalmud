import VerifiedTalmud.Catalog
/-! 104b:1. Use the aligned quantities in log. The two-bull reading would require completion. Two rams and one lamb give a mixed total. Arithmetic distinguishes the readings but leaves the vow’s interpretation unresolved. -/
namespace Talmud.ElevenLogAndTwoPossibleIntentions
open Catalog

def words : List String := ["מיבעיא", "לי", "מאי", "גברא", "לשני", "פרים", "קא", "מכוין", "ועד", "דממלי", "להו", "לא", "קרבי", "או", "דלמא", "לשני", "אילים", "וכבש", "אחד", "קמכווין", "תרי", "מחד", "מינא", "וחד", "מחד", "מינא", "אמרינן", "או", "לא", "מאי", "תיקו:"]

abbrev wine (bulls rams lambs : Nat) := 6*bulls + 4*rams + 3*lambs
abbrev needed (mixed : Bool) := if mixed then wine 0 2 1 else wine 2 0 0

theorem textualCase  :
    ((words.drop 4).take 9 = ["לשני", "פרים", "קא", "מכוין", "ועד", "דממלי", "להו", "לא", "קרבי"]) ∧
    (needed false = 12 ∧ needed false - 11 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (mixed : Bool) :
    ((words.drop 13).take 7 = ["או", "דלמא", "לשני", "אילים", "וכבש", "אחד", "קמכווין"] ∧
     (words.drop 26).take 5 = ["אמרינן", "או", "לא", "מאי", "תיקו:"]) ∧
    (needed mixed = 11 ↔ mixed = true) := by
  refine ⟨by decide, ?_⟩
  cases mixed <;> decide

end Talmud.ElevenLogAndTwoPossibleIntentions
