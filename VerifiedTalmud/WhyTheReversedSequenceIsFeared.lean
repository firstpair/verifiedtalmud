import VerifiedTalmud.Catalog
/-! 32a:3. Take two wives of the same deceased brother in the mistaken inference. This rule bars subsequent levirate marriage once release has already closed the opportunity. Apply the same test in both orders. A pair of different actions always admits a bad order. Restricting both to release avoids it. This tests just the stated danger. -/
namespace Talmud.WhyTheReversedSequenceIsFeared
open Catalog

def words : List String := ["אלא", "גזירה", "דילמא", "חליץ", "ברישא", "והדר", "מייבם", "וקם", "ליה", "באשר", "לא", "יבנה", "ורחמנא", "אמר", "כיון", "שלא", "בנה", "שוב", "לא", "יבנה"]

def context32ap2 : List String := ["ויאמרו", "אי", "דמייבם", "והדר", "חליץ", "הכי", "נמי"]
inductive Act where
  | release | marry
  deriving DecidableEq
def forbidden (first second : Act) := first == .release && second == .marry

theorem textualCase (a b : Act) :
    ((words.drop 1).take 6 = ["גזירה", "דילמא", "חליץ", "ברישא", "והדר", "מייבם"] ∧
     (words.drop 14).take 6 = ["כיון", "שלא", "בנה", "שוב", "לא", "יבנה"]) ∧
    (forbidden a b = true ↔ a = .release ∧ b = .marry) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Act) :
    ((words.drop 0).take 7 = ["אלא", "גזירה", "דילמא", "חליץ", "ברישא", "והדר", "מייבם"]) ∧
    (((context32ap2.drop 1).take 6 = ["אי", "דמייבם", "והדר", "חליץ", "הכי", "נמי"]) ∧ ((forbidden a b = true ∨ forbidden b a = true) ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhyTheReversedSequenceIsFeared
