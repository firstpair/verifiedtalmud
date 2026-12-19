import VerifiedTalmud.Catalog
/-! 70b:15. Wind view exiles; convulsion view does not. Wind view does not exile; convulsion view does. -/
namespace Talmud.WindOrConvulsionExile
open Catalog

def words : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דשחטיה", "בביתא", "דשישא", "ופירכס", "אי", "נמי", "דשחטיה", "בברא", "ולא", "פירכס:"]

abbrev exileByWind4443 (outdoors : Bool) : Bool := !outdoors
abbrev exileByConvulsion4443 (convulsed : Bool) : Bool := !convulsed

theorem textualCase  :
    ((words.drop 4).take 4 = ["דשחטיה", "בביתא", "דשישא", "ופירכס"]) ∧
    (exileByWind4443 false = true ∧ exileByConvulsion4443 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["דשחטיה", "בברא", "ולא", "פירכס:"]) ∧
    (exileByWind4443 true = false ∧ exileByConvulsion4443 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WindOrConvulsionExile
