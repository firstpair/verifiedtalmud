import VerifiedTalmud.Catalog
/-! 62b:1–2. People’s impurity. Impurity name. -/
namespace Talmud.ImpurityOfPersons
open Catalog

def paragraph1 : List String := ["בטומאת", "בשר", "היכא", "הותרה", "אלא", "פשיטא", "בטומאת", "גברי", "והיכא", "הותרה", "מכללה", "בציבור"]
def paragraph2 : List String := ["רישא", "בטומאת", "בשר", "סיפא", "בטומאת", "גברי", "אין", "שם", "טומאה", "קפריך"]

def words : List String := paragraph1 ++ paragraph2
abbrev persons4863 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 4 = ["אלא", "פשיטא", "בטומאת", "גברי"]) ∧
    (persons4863 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["אין", "שם", "טומאה", "קפריך"]) ∧
    (persons4863 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityOfPersons
