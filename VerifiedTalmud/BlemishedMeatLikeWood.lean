import VerifiedTalmud.Catalog
/-! 77b:5–6. Like wood. Here repulsive. -/
namespace Talmud.BlemishedMeatLikeWood
open Catalog

def paragraph5 : List String := ["אי", "הכי", "רואה", "הא", "רחמנא", "אכשריה", "לדבריהם", "קאמר", "להו", "לדידי", "רחמנא", "אכשריה", "לדידכו", "אודו", "לי", "מיהא", "בשר", "בעלת", "מום", "כעצים", "דמי", "מידי", "דהוה", "אבשר", "חטאת"]
def paragraph6 : List String := ["ורבנן", "הכא", "מאיסי", "התם", "לא", "מאיסי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev repulsive4480 : Bool := true

theorem textualCase  :
    ((words.drop 16).take 5 = ["בשר", "בעלת", "מום", "כעצים", "דמי"]) ∧
    (repulsive4480 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["ורבנן", "הכא", "מאיסי", "התם", "לא", "מאיסי:"]) ∧
    (repulsive4480 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedMeatLikeWood
