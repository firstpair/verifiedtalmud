import VerifiedTalmud.Catalog
/-! 136a:26. Count growth in common units across two ownership periods. The result concerns the base assessed, before computing a gift. The question proposes an analogy. Compare it with counting the entire fleece at shearing under a liable owner. -/
namespace Talmud.GrowthBeforePurchaseInTheFleeceAnalogy
open Catalog

def words : List String := ["אי", "מה", "תרומה", "גדל", "בחיוב", "חייב", "גדל", "בפטור", "פטור", "אף", "ראשית", "הגז", "נמי", "גדל", "בחיוב", "חייב", "בפטור", "פטור"]

abbrev cropDue (liable _exemptPart : Nat) := liable
abbrev fleeceDue (extendRule : Bool) (liable exemptPart : Nat) := if extendRule then cropDue liable exemptPart else liable + exemptPart

theorem textualCase (l e : Nat) :
    ((words.drop 0).take 9 = ["אי", "מה", "תרומה", "גדל", "בחיוב", "חייב", "גדל", "בפטור", "פטור"]) ∧
    (l + e - cropDue l e = e) := by
  refine ⟨by decide, ?_⟩
  unfold cropDue
  omega

theorem consequence (l e : Nat) :
    ((words.drop 9).take 9 = ["אף", "ראשית", "הגז", "נמי", "גדל", "בחיוב", "חייב", "בפטור", "פטור"]) ∧
    (fleeceDue true l e < fleeceDue false l e ↔ 0 < e) := by
  refine ⟨by decide, ?_⟩
  simp [fleeceDue, cropDue]

end Talmud.GrowthBeforePurchaseInTheFleeceAnalogy
