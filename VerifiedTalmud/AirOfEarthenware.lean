import VerifiedTalmud.Catalog
/-! 20b:1. The flag says whether it is earthenware. Not from their air. -/
namespace Talmud.AirOfEarthenware
open Catalog

def words : List String := ["ת\"ל", "(ויקרא", "יא,", "לג)", "כל", "אשר", "בתוכו", "יטמא", "וסמיך", "ליה", "מכל", "האוכל", "אוכל", "מטמא", "מאויר", "כלי", "חרס", "ואין", "כל", "הכלים", "מטמאין", "מאויר", "כלי", "חרס:"]

abbrev contaminates3686 (earthenware : Bool) : Bool := earthenware

theorem textualCase  :
    ((words.drop 4).take 4 = ["כל", "אשר", "בתוכו", "יטמא"]) ∧
    (contaminates3686 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 7 = ["ואין", "כל", "הכלים", "מטמאין", "מאויר", "כלי", "חרס:"]) ∧
    (contaminates3686 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AirOfEarthenware
