import VerifiedTalmud.Catalog
/-! 30a:7–9. The first field records permission to discharge the water, granted only in the rainy season. The second field records payment for damage caused by the drainage in either season. -/
namespace Talmud.SeasonalDrainageAndDamages
open Catalog

def paragraph7 : List String := ["ותרתי", "למה", "לי"]
def paragraph8 : List String := ["חדא", "בימות", "החמה", "וחדא", "בימות", "הגשמים"]
def paragraph9 : List String := ["דתניא", "כל", "אלו", "שאמרו", "פותקין", "ביבותיהן", "וגורפין", "מערותיהן", "בימות", "החמה", "אין", "להן", "רשות", "ובימות", "הגשמים", "יש", "להם", "רשות", "ואע\"פ", "שברשות", "אם", "הזיקו", "חייבין", "לשלם:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev drainage170 (rain damage : Bool) := (rain, damage)

theorem textualCase (d : Bool) :
    ((words.drop 0).take 3 = ["ותרתי", "למה", "לי"] ∧
     (words.drop 3).take 6 = ["חדא", "בימות", "החמה", "וחדא", "בימות", "הגשמים"] ∧
     (words.drop 17).take 10 = ["בימות", "החמה", "אין", "להן", "רשות", "ובימות", "הגשמים", "יש", "להם", "רשות"]) ∧
    ((drainage170 false d).1 = false ∧ (drainage170 true d).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    ((words.drop 27).take 6 = ["ואע\"פ", "שברשות", "אם", "הזיקו", "חייבין", "לשלם:"]) ∧
    ((drainage170 r true).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SeasonalDrainageAndDamages
