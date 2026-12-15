import VerifiedTalmud.Catalog
/-! 72b:8. Illustrate the strict and lenient counts with five groups bringing their contribution elsewhere. Keep the number of groups fixed and vary the school. -/
namespace Talmud.WhereTheCourtyardContributionIsCollected
open Catalog

def words : List String := ["תנא", "במה", "דברים", "אמורים", "כשמוליכין", "את", "עירובן", "למקום", "אחר", "אבל", "אם", "היה", "עירובן", "בא", "אצלן", "דברי", "הכל", "עירוב", "אחד", "לכולן"]

abbrev shares (away strict : Bool) (groups : Nat) := if away && strict then groups else 1

theorem textualCase  :
    ((words.drop 4).take 5 = ["כשמוליכין", "את", "עירובן", "למקום", "אחר"]) ∧
    (shares true true 5 = 5 ∧ shares true false 5 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 9).take 11 = ["אבל", "אם", "היה", "עירובן", "בא", "אצלן", "דברי", "הכל", "עירוב", "אחד", "לכולן"]) ∧
    (shares false s 5 = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhereTheCourtyardContributionIsCollected
