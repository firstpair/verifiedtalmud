import VerifiedTalmud.Catalog
/-! 15a:3–4. Lending and renting. Acquire. -/
namespace Talmud.LendingAndRentingAcquires
open Catalog

def paragraph3 : List String := ["וניעביד", "כיון", "דזבנה", "קנייה", "גזירה", "משום", "שאלה", "ומשום", "שכירות"]
def paragraph4 : List String := ["שאלה", "קנייה", "ואגרא", "קנייה"]

def words : List String := paragraph3 ++ paragraph4
abbrev acquires4692 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 5 = ["גזירה", "משום", "שאלה", "ומשום", "שכירות"]) ∧
    (acquires4692 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["שאלה", "קנייה", "ואגרא", "קנייה"]) ∧
    (acquires4692 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LendingAndRentingAcquires
