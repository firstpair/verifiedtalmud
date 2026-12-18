import VerifiedTalmud.Catalog
import VerifiedTalmud.KavOfMelognaForPassoverDough
/-! 48b:1. Use a common unit for one quarter and the unspecified addition. The local kav is equated to their combined measure without fixing the size of the addition. Rav’s statement begins on 48a:18. Use his maximum for the Passover batch and the same local kav as the minimum for halla. -/
namespace Talmud.TheLocalKavAndTheFiveQuarters
open Catalog

def words : List String := ["חמשת", "רבעים", "קמח", "ועוד", "חייבין", "בחלה", "הכי", "קאמר", "קבא", "מלוגנאי", "נמי", "אהאי", "שיעורא", "קאי"]

abbrev allowed1698 := Talmud.KavOfMelognaForPassoverDough.doughAllowed
abbrev threshold1698 (quarter extra : Nat) := 5 * quarter + extra
def inPassage (p : Person) : Bool := [«rav»].contains p

theorem textualCase (q e : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["חמשת", "רבעים", "קמח", "ועוד", "חייבין", "בחלה"]) ∧
    (threshold1698 q e > 5*q ↔ e > 0) := by
  refine ⟨by decide, ?_⟩
  unfold threshold1698
  omega

theorem consequence (k : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 6 = ["קבא", "מלוגנאי", "נמי", "אהאי", "שיעורא", "קאי"]) ∧
    (allowed1698 k = true ∧ 1 ≤ k ↔ k = 1) := by
  refine ⟨by decide, ?_⟩
  simp [allowed1698, Talmud.KavOfMelognaForPassoverDough.doughAllowed]; omega

end Talmud.TheLocalKavAndTheFiveQuarters
