import VerifiedTalmud.Catalog
/-! 10a:22. The question quotes a three-word clause with rock as the middle noun. Artist replaces rock within the same negative comparison. -/
namespace Talmud.RockAndArtist
open Catalog

def words : List String := ["מאי", "אין", "צור", "כאלהינו", "אין", "צייר", "כאלהינו"]

abbrev phrase541 (n : Nat) := (words.drop n).take 3

theorem textualCase  :
    ((words.drop 1).take 3 = ["אין", "צור", "כאלהינו"]) ∧
    (phrase541 1 = ["אין", "צור", "כאלהינו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["אין", "צייר", "כאלהינו"]) ∧
    (phrase541 4 = ["אין", "צייר", "כאלהינו"] ∧ (phrase541 1)[1]? ≠ (phrase541 4)[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RockAndArtist
