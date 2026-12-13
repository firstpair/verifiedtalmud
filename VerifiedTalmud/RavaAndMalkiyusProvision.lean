import VerifiedTalmud.Catalog
/-! 113a:10. Rava praises Rav Malkiyu by comparison with a single benefit. In an illustrative additive model with a fixed cost of four hundred, the added benefit makes the difference exactly when it covers a positive shortfall. When the earlier benefit and cost break even, a second benefit preserves that comparison at a higher cost exactly when it offsets the increase. The text gives no price for the alternative. -/
namespace Talmud.RavaAndMalkiyusProvision
open Catalog

def words : List String := ["ההוא", "חרש", "דהוה", "בשבבותיה", "דרב", "מלכיו", "אנסביה", "איתתא", "וכתב", "לה", "ארבע", "מאה", "זוזי", "מנכסיה", "אמר", "רבא", "מאן", "חכים", "כרב", "מלכיו", "דגברא", "רבה", "הוא", "קסבר", "אילו", "רצה", "שפחה", "לשמשו", "מי", "לא", "זבנינן", "ליה", "כ\"ש", "הכא", "דאיכא", "תרתי"]

def netBetter (cost value extra : Nat) := cost ≤ value + extra

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  if p = «rav-malkiyu» then decide ((words.drop 4).take 2 = ["דרב", "מלכיו"]) else
  false

theorem textualCase (v x : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-malkiyu» = true ∧
     (words.drop 8).take 6 = ["וכתב", "לה", "ארבע", "מאה", "זוזי", "מנכסיה"] ∧
     (words.drop 32).take 4 = ["כ\"ש", "הכא", "דאיכא", "תרתי"]) ∧
    ((netBetter 400 v x ∧ ¬ netBetter 400 v 0) ↔ 0 < 400-v ∧ 400-v ≤ x) := by
  refine ⟨by decide, ?_⟩
  unfold netBetter
  omega

theorem consequence (v d x : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-malkiyu» = true ∧
     (words.drop 28).take 4 = ["מי", "לא", "זבנינן", "ליה"] ∧
     (words.drop 32).take 4 = ["כ\"ש", "הכא", "דאיכא", "תרתי"]) ∧
    (netBetter (v+d) v x ↔ d ≤ x) := by
  refine ⟨by decide, ?_⟩
  unfold netBetter
  omega

end Talmud.RavaAndMalkiyusProvision
