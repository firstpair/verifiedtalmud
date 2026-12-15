import VerifiedTalmud.Catalog
/-! 30a:14. The coordinates represent the preferred criterion followed by the other criterion for a given option. Compare standing alone under the first view with adjacency alone under the second. -/
namespace Talmud.StandingOrJoiningRedemptionToPrayer
open Catalog

def words : List String := ["במאי", "קמיפלגי", "מר", "סבר", "תפלה", "מעומד", "עדיף", "ומר", "סבר", "מסמך", "גאולה", "לתפלה", "עדיף"]

abbrev preference55 (standingFirst standing adjacent : Bool) := if standingFirst then (standing,adjacent) else (adjacent,standing)

theorem textualCase (s a : Bool) :
    ((words.drop 2).take 5 = ["מר", "סבר", "תפלה", "מעומד", "עדיף"] ∧
     (words.drop 7).take 6 = ["ומר", "סבר", "מסמך", "גאולה", "לתפלה", "עדיף"]) ∧
    (preference55 true s a ≠ preference55 false s a ↔ s ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence  :
    ((words.drop 4).take 3 = ["תפלה", "מעומד", "עדיף"] ∧
     (words.drop 9).take 4 = ["מסמך", "גאולה", "לתפלה", "עדיף"]) ∧
    (preference55 true true false = preference55 false false true ∧ (preference55 true true false).1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StandingOrJoiningRedemptionToPrayer
