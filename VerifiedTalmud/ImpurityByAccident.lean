import VerifiedTalmud.Catalog
/-! 101b:2. The flag says whether impurity came by accident. Impurity came beyond their control. -/
namespace Talmud.ImpurityByAccident
open Catalog

def words : List String := ["איבעי", "להו", "לשהוייה", "ולמיכלא", "באורתא", "טומאה", "באונס", "באתה"]

abbrev burned2710 (accidentalImpurity : Bool) : Bool := accidentalImpurity

theorem textualCase  :
    ((words.drop 0).take 5 = ["איבעי", "להו", "לשהוייה", "ולמיכלא", "באורתא"]) ∧
    (burned2710 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["טומאה", "באונס", "באתה"]) ∧
    (burned2710 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityByAccident
