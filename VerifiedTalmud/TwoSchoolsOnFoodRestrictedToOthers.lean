import VerifiedTalmud.Catalog
/-! 30a:21. For wine for a nazirite and teruma for an Israelite, model the stated rulings by varying whether fitness for someone else suffices. The intended beneficiary cannot drink the wine while another person can. In this example the permission agrees with the school of Hillel. -/
namespace Talmud.TwoSchoolsOnFoodRestrictedToOthers
open Catalog

def words : List String := ["מערבין", "לנזיר", "ביין", "כו':", "מתני'", "דלא", "כב\"ש", "דתניא", "ב\"ש", "אומרים", "אין", "מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה", "ב\"ה", "אומרים", "מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה", "אמרו", "להן", "ב\"ה", "לב\"ש", "אי", "אתם", "מודים"]

abbrev eligible166 (personal others allowOthers : Bool) := personal || (others && allowOthers)

theorem textualCase (p o : Bool) :
    ((words.drop 8).take 8 = ["ב\"ש", "אומרים", "אין", "מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה"] ∧
     (words.drop 16).take 7 = ["ב\"ה", "אומרים", "מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה"]) ∧
    (eligible166 p o false ≠ eligible166 p o true ↔ p = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

theorem consequence  :
    ((words.drop 0).take 4 = ["מערבין", "לנזיר", "ביין", "כו':"] ∧
     (words.drop 4).take 3 = ["מתני'", "דלא", "כב\"ש"]) ∧
    (eligible166 false true true = true ∧ eligible166 false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSchoolsOnFoodRestrictedToOthers
