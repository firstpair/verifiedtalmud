import VerifiedTalmud.Catalog
/-! 17a:1. The argument on 16b treats distance as a reason for permission. Model sufficiency by an unspecified lower bound and assume greater distance now. A threshold strictly above the former distance and at most the current one separates the two cases. The passage gives no numerical distances. -/
namespace Talmud.GreaterDistanceInTheExileInference
open Catalog

def words : List String := ["וכ\"ש", "השתא", "דארחיקו", "להו", "טפי"]

abbrev distant79 (threshold distance : Nat) := threshold ≤ distance

theorem textualCase (t old now : Nat) :
    ((words.drop 0).take 5 = ["וכ\"ש", "השתא", "דארחיקו", "להו", "טפי"]) ∧
    (distant79 t old → old < now → distant79 t now) := by
  refine ⟨by decide, ?_⟩
  unfold distant79
  omega

theorem consequence (t old now : Nat) :
    ((words.drop 2).take 3 = ["דארחיקו", "להו", "טפי"]) ∧
    ((distant79 t now ∧ ¬ distant79 t old) ↔ old < t ∧ t ≤ now) := by
  refine ⟨by decide, ?_⟩
  unfold distant79
  omega

end Talmud.GreaterDistanceInTheExileInference
