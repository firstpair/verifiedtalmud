import VerifiedTalmud.Catalog
/-! 73a:12. The flag says whether the other is lesser. Enmity exists. -/
namespace Talmud.NoEnmityWithEquals
open Catalog

def words : List String := ["כי", "לית", "ליה", "איבה", "בדכוותיה", "בדזוטר", "מיניה", "אית", "ליה"]

abbrev enmity3676 (lesser : Bool) : Bool := lesser

theorem textualCase  :
    ((words.drop 0).take 5 = ["כי", "לית", "ליה", "איבה", "בדכוותיה"]) ∧
    (enmity3676 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["בדזוטר", "מיניה", "אית", "ליה"]) ∧
    (enmity3676 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoEnmityWithEquals
