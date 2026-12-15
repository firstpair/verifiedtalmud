import VerifiedTalmud.Catalog
/-! 68b:10. Use comparable units and a shared threshold. The first rule sums both forbidden quantities and Rabbi Shimon tests them separately. Use nonnegative quantities. The converse fails when only the sum reaches the threshold. -/
namespace Talmud.CombiningOrlaAndVineyardMixtures
open Catalog

def words : List String := ["דתנן", "הערלה", "וכלאי", "הכרם", "מצטרפין", "ר\"ש", "אומר", "אין", "מצטרפין"]

abbrev jointly (a b threshold : Nat) := threshold ≤ a + b
abbrev separately (a b threshold : Nat) := threshold ≤ a ∨ threshold ≤ b

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (a b t : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 4 = ["הערלה", "וכלאי", "הכרם", "מצטרפין"] ∧
     (words.drop 5).take 4 = ["ר\"ש", "אומר", "אין", "מצטרפין"]) ∧
    (jointly a b t ∧ ¬ separately a b t ↔ a < t ∧ b < t ∧ t ≤ a + b) := by
  refine ⟨by decide, ?_⟩
  unfold jointly separately; omega

theorem consequence (a b t : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 4 = ["ר\"ש", "אומר", "אין", "מצטרפין"]) ∧
    (separately a b t → jointly a b t) := by
  refine ⟨by decide, ?_⟩
  unfold jointly separately; omega

end Talmud.CombiningOrlaAndVineyardMixtures
