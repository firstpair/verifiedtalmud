import VerifiedTalmud.Catalog
/-! 139b:3. In the comparison of otherwise eligible wild animals and birds, the aligned mishna includes both availability classes for covering. Sending away requires a bird not already at hand. The contrast concerns availability. The ensuing interpretation of the verse is left open here. -/
namespace Talmud.TheQuestionAboutTheChanceNest
open Catalog

def words : List String := ["חומר", "בכסוי", "וכו':", "תנו", "רבנן", "(דברים", "כב,", "ו)", "כי", "יקרא", "קן", "צפור", "לפניך", "מה", "ת\"ל"]

abbrev scope409 (bird available : Bool) := (true, bird && !available)

theorem textualCase (b a : Bool) :
    ((words.drop 0).take 3 = ["חומר", "בכסוי", "וכו':"]) ∧
    ((scope409 b a).1 ≠ (scope409 b a).2 ↔ b = false ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence  :
    ((words.drop 8).take 7 = ["כי", "יקרא", "קן", "צפור", "לפניך", "מה", "ת\"ל"]) ∧
    (scope409 true false = (true,true) ∧ scope409 true true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheQuestionAboutTheChanceNest
