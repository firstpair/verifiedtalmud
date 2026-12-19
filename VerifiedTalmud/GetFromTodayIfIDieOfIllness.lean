import VerifiedTalmud.Catalog
/-! 72b:15. Today if I die. Recovered. -/
namespace Talmud.GetFromTodayIfIDieOfIllness
open Catalog

def words : List String := ["זה", "גיטיך", "מהיום", "אם", "מתי", "מחולי", "זה", "ועמד", "והלך", "בשוק", "כו':"]

abbrev conditional5154 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["זה", "גיטיך", "מהיום", "אם", "מתי", "מחולי", "זה"]) ∧
    (conditional5154 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["ועמד", "והלך", "בשוק", "כו':"]) ∧
    (conditional5154 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GetFromTodayIfIDieOfIllness
