import VerifiedTalmud.Catalog
/-! 91b:4–5. Asked. Confined in a hall. -/
namespace Talmud.ConfinedInBanquetHall
open Catalog

def paragraph4 : List String := ["דכוותה", "גבי", "הרעת", "אחרים", "להשיבם", "בתענית", "אחרים", "מי", "מותיב", "להו", "בתעניתא"]
def paragraph5 : List String := ["אין", "דמהדק", "להו", "באנדרונא"]

def words : List String := paragraph4 ++ paragraph5
abbrev confined4843 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 5 = ["אחרים", "מי", "מותיב", "להו", "בתעניתא"]) ∧
    (confined4843 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["אין", "דמהדק", "להו", "באנדרונא"]) ∧
    (confined4843 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConfinedInBanquetHall
