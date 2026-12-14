import VerifiedTalmud.Catalog
/-! 14a:5–6. Women use two cloths, one for him and one for her; modest women prepare a third. The first flag marks blood on his cloth, the second blood on hers found at once. Blood on hers found later makes them impure by doubt, with no offering. -/
namespace Talmud.TwoClothsAndAThird
open Catalog

def paragraph5 : List String := ["מתני׳", "דרך", "בנות", "ישראל", "משמשות", "בשני", "עדים", "אחד", "לו", "ואחד", "לה", "והצנועות", "מתקנות", "שלישי", "לתקן", "את", "הבית"]
def paragraph6 : List String := ["נמצא", "על", "שלו", "טמאין", "וחייבין", "קרבן", "נמצא", "על", "שלה", "אותיום", "טמאין", "וחייבין", "בקרבן", "נמצא", "על", "שלה", "לאחר", "זמן", "טמאין", "מספק", "ופטורים", "מן", "הקרבן"]

def words : List String := paragraph5 ++ paragraph6
abbrev cloths (modest : Bool) : Nat := if modest then 3 else 2
abbrev offering (onHis immediately : Bool) := onHis || immediately

theorem textualCase  :
    ((words.drop 11).take 3 = ["והצנועות", "מתקנות", "שלישי"]) ∧
    (cloths true = cloths false + 1 ∧ cloths false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h i : Bool) :
    ((words.drop 30).take 10 = ["נמצא", "על", "שלה", "לאחר", "זמן", "טמאין", "מספק", "ופטורים", "מן", "הקרבן"]) ∧
    (offering h i = false ↔ (h = false ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

end Talmud.TwoClothsAndAThird
