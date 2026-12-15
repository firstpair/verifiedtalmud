import VerifiedTalmud.Catalog
/-! 115a:14. Fix a number below the numerical limit. The additional wording addresses diversion of the king’s heart. Compare the two prohibitions with the numerical limit taken by itself. -/
namespace Talmud.TwoLimitsOnRoyalMarriage
open Catalog

def words : List String := ["ור\"ש", "מכדי", "בעלמא", "דרשינן", "טעמא", "דקרא", "לכתוב", "רחמנא", "לא", "ירבה", "ולא", "בעינן", "לא", "יסור", "ואנא", "ידענא", "מאי", "טעמא", "לא", "ירבה", "משום", "דלא", "יסור", "לא", "יסור", "דכתב", "רחמנא", "למה", "לי", "אפילו", "אחת", "ומסירה", "את", "לבו", "הרי", "זה", "לא", "ישאנה:"]

abbrev forbidden (excessive diverts : Bool) := excessive || diverts

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["לכתוב", "רחמנא", "לא", "ירבה"] ∧
     (words.drop 29).take 9 = ["אפילו", "אחת", "ומסירה", "את", "לבו", "הרי", "זה", "לא", "ישאנה:"]) ∧
    (forbidden false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 6 = ["לא", "יסור", "דכתב", "רחמנא", "למה", "לי"] ∧
     (words.drop 29).take 9 = ["אפילו", "אחת", "ומסירה", "את", "לבו", "הרי", "זה", "לא", "ישאנה:"]) ∧
    (forbidden e d ≠ e ↔ e = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.TwoLimitsOnRoyalMarriage
