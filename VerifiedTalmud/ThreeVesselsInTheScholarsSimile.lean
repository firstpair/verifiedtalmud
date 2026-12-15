import VerifiedTalmud.Catalog
/-! 52b:1. Assign gold, silver and earthenware descending ranks in the observer’s perception in this simile. Restrict the closing remark to the broken earthenware vessel. -/
namespace Talmud.ThreeVesselsInTheScholarsSimile
open Catalog

def words : List String := ["למה", "תלמיד", "חכם", "דומה", "לפני", "עם", "הארץ", "בתחלה", "דומה", "לקיתון", "של", "זהב", "סיפר", "הימנו", "דומה", "לקיתון", "של", "כסף", "נהנה", "ממנו", "דומה", "לקיתון", "של", "חרש", "כיון", "שנשבר", "שוב", "אין", "לו", "תקנה"]

inductive Stage where | first | conversation | benefit deriving DecidableEq
abbrev rank : Stage → Nat | .first => 3 | .conversation => 2 | .benefit => 1
abbrev loss (s : Stage) (broken : Bool) := s = .benefit ∧ broken = true

theorem textualCase  :
    ((words.drop 7).take 5 = ["בתחלה", "דומה", "לקיתון", "של", "זהב"] ∧
     (words.drop 12).take 6 = ["סיפר", "הימנו", "דומה", "לקיתון", "של", "כסף"] ∧
     (words.drop 18).take 6 = ["נהנה", "ממנו", "דומה", "לקיתון", "של", "חרש"]) ∧
    (rank .first > rank .conversation ∧ rank .conversation > rank .benefit) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Stage) (b : Bool) :
    ((words.drop 21).take 9 = ["לקיתון", "של", "חרש", "כיון", "שנשבר", "שוב", "אין", "לו", "תקנה"]) ∧
    (loss s b ↔ rank s = 1 ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.ThreeVesselsInTheScholarsSimile
