import VerifiedTalmud.Catalog
/-! 76a:10. The flag says whether the lower substance, the milk, is hot. It is rinsed. -/
namespace Talmud.TheLowerPrevails
open Catalog

def words : List String := ["תניא", "אידך", "בשר", "רותח", "שנפל", "לתוך", "חלב", "רותח", "וכן", "צונן", "שנפל", "לתוך", "חם", "אסור", "חם", "לתוך", "צונן", "וצונן", "לתוך", "צונן", "מדיח", "חם", "לתוך", "צונן", "מדיח", "כיון", "דחם", "הוא", "אדמיקר", "ליה", "אי", "אפשר", "דלא", "בלע", "פורתא", "קליפה", "מיהא", "ניבעי", "אלא", "אימא", "חם", "לתוך", "צונן", "קולף", "צונן", "לתוך", "צונן", "מדיח"]

abbrev forbidden2471 (lowerHot : Bool) : Bool := lowerHot

theorem textualCase  :
    ((words.drop 2).take 12 = ["בשר", "רותח", "שנפל", "לתוך", "חלב", "רותח", "וכן", "צונן", "שנפל", "לתוך", "חם", "אסור"]) ∧
    (forbidden2471 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["חם", "לתוך", "צונן", "וצונן", "לתוך", "צונן", "מדיח"]) ∧
    (forbidden2471 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLowerPrevails
