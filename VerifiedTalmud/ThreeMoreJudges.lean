import VerifiedTalmud.Catalog
/-! 17a:17. Derived. Three. -/
namespace Talmud.ThreeMoreJudges
open Catalog

def words : List String := ["מניין", "להביא", "עוד", "שלשה:"]

abbrev more3657 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 2 = ["מניין", "להביא"]) ∧
    (more3657 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["עוד", "שלשה:"]) ∧
    (more3657 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeMoreJudges
