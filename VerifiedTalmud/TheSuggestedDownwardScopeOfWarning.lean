import VerifiedTalmud.Catalog
/-! 80b:3. Order severities from low to high. Under the inference drawn here a higher warning covers a lower level without implying the converse. Assume each initial warning matches its own level. The lesser level is the greatest covered by both under the proposed reading. -/
namespace Talmud.TheSuggestedDownwardScopeOfWarning
open Catalog

def words : List String := ["כל", "חייבי", "מיתות:", "ש\"מ", "מותרה", "לדבר", "חמור", "הוי", "מותרה", "לדבר", "קל"]

abbrev covers230 (warned actual : Nat) := actual ≤ warned

theorem textualCase (l h : Nat) :
    ((words.drop 4).take 7 = ["מותרה", "לדבר", "חמור", "הוי", "מותרה", "לדבר", "קל"]) ∧
    (l < h → covers230 h l ∧ ¬ covers230 l h) := by
  refine ⟨by decide, ?_⟩
  unfold covers230
  omega

theorem consequence (a b x : Nat) :
    ((words.drop 0).take 3 = ["כל", "חייבי", "מיתות:"] ∧
     (words.drop 3).take 4 = ["ש\"מ", "מותרה", "לדבר", "חמור"]) ∧
    (covers230 a (min a b) ∧ covers230 b (min a b) ∧ (covers230 a x → covers230 b x → x ≤ min a b)) := by
  refine ⟨by decide, ?_⟩
  unfold covers230
  omega

end Talmud.TheSuggestedDownwardScopeOfWarning
