import VerifiedTalmud.Catalog
/-! 23b:1–2. Creeping impurity. Then sprinkling needed. -/
namespace Talmud.LikeCreepingImpurity
open Catalog

def paragraph1 : List String := ["עשאוה", "כטמא", "שרץ"]
def paragraph2 : List String := ["אלא", "מעתה", "לא", "תטמא", "אדם", "אלמה", "תניא", "חותכה", "ומטבילה", "טעון", "טבילה", "ואלא", "עשאוה", "כטמא", "מת", "אי", "הכי", "תיבעי", "הזאת", "שלישי", "ושביעי"]

def words : List String := paragraph1 ++ paragraph2
abbrev sprinkling4013 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["עשאוה", "כטמא", "שרץ"]) ∧
    (sprinkling4013 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 10 = ["ואלא", "עשאוה", "כטמא", "מת", "אי", "הכי", "תיבעי", "הזאת", "שלישי", "ושביעי"]) ∧
    (sprinkling4013 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeCreepingImpurity
