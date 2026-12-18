import VerifiedTalmud.Catalog
/-! 105b:12. Causes: 0 wine, 1 beer, 2 water. Beer cures wine; water cures beer. None: “poverty follows the poor”. -/
namespace Talmud.RemediesForCatarrh
open Catalog

def words : List String := ["לכרסם", "דחמרא", "שיכרא", "דשיכרא", "מיא", "דמיא", "לית", "ליה", "תקנתא", "והיינו", "דאמרי", "אינשי", "בתר", "עניא", "אזלא", "עניותא"]

abbrev remedy2461 (cause : Nat) : Option Nat := if cause < 2 then some (cause + 1) else none

theorem textualCase  :
    ((words.drop 0).take 5 = ["לכרסם", "דחמרא", "שיכרא", "דשיכרא", "מיא"]) ∧
    (remedy2461 0 = some 1 ∧ remedy2461 1 = some 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["דמיא", "לית", "ליה", "תקנתא"]) ∧
    (remedy2461 2 = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemediesForCatarrh
