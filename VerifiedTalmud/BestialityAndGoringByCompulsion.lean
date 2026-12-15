import VerifiedTalmud.Catalog
/-! 40b:19–20. For bestiality, compulsion is like willful action and the animal is disqualified; for goring it is not. The flags mark compulsion and bestiality. The owner of an animal that gored pays ransom; the owner of one that engaged in bestiality does not. The flags mark goring and bestiality. -/
namespace Talmud.BestialityAndGoringByCompulsion
open Catalog

def paragraph19 : List String := ["רובע", "עשה", "בו", "אונס", "כרצון", "נוגח", "לא", "עשה", "בו", "אונס", "כרצון", "נוגח", "משלם", "כופר", "רובע", "אינו", "משלם", "את", "הכופר", "לפיכך", "הוצרך", "לומר", "רובע", "והוצרך", "לומר", "נוגח"]
def paragraph20 : List String := ["קתני", "מיהת", "רובע", "עשה", "בו", "אונס", "כרצון", "נוגח", "לא", "עשה", "בו", "אונס", "כרצון", "למאי", "הלכתא", "לאו", "לקרבן"]

def words : List String := paragraph19 ++ paragraph20
abbrev disqualified (compelled bestiality : Bool) : Bool := bestiality || !compelled
abbrev ransom (gores bestiality : Bool) : Bool := gores && !bestiality

theorem textualCase (c : Bool) :
    ((words.drop 0).take 5 = ["רובע", "עשה", "בו", "אונס", "כרצון"]) ∧
    (disqualified c true = true ∧ disqualified true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g : Bool) :
    ((words.drop 11).take 8 = ["נוגח", "משלם", "כופר", "רובע", "אינו", "משלם", "את", "הכופר"]) ∧
    (ransom true false = true ∧ ransom g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BestialityAndGoringByCompulsion
