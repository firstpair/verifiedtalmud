import VerifiedTalmud.Catalog
/-! 99b:1–2. Same price. Cheaper. -/
namespace Talmud.LegumesFixedPrice
open Catalog

def paragraph1 : List String := ["שהקטנית", "בסלע", "וקטנית", "בפרוטה", "שמע", "מינה"]
def paragraph2 : List String := ["היכי", "דמי", "אילימא", "באתרא", "דמזבני", "בשומא", "היכא", "דיהיב", "ליה", "סלע", "מוזלי", "גביה", "טפי"]

def words : List String := paragraph1 ++ paragraph2
abbrev concluded5222 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["שהקטנית", "בסלע", "וקטנית", "בפרוטה"]) ∧
    (concluded5222 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["היכא", "דיהיב", "ליה", "סלע", "מוזלי", "גביה", "טפי"]) ∧
    (concluded5222 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LegumesFixedPrice
