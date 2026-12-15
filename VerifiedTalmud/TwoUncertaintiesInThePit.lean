import VerifiedTalmud.Catalog
/-! 9b:2–3. The first input indicates whether the material originally present was a fetus. The second records removal. Even without removal the revised account leaves the first question open. Absence can be explained by initial absence or subsequent removal. The question of sex is conditional on an affirmative answer to the first inquiry. -/
namespace Talmud.TwoUncertaintiesInThePit
open Catalog

def paragraph2 : List String := ["והא", "הכא", "דודאי", "הטילה", "וספק", "גררוהו", "וספק", "לא", "גררוהו", "ההיא", "שעתא", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי", "לא", "תימא", "שהטילה", "נפל", "לבור", "אלא", "אימא", "שהפילה", "כמין", "נפל", "לבור", "והוי", "ספק", "וספק"]
def paragraph3 : List String := ["והא", "לידע", "אם", "זכר", "הוא", "אם", "נקבה", "היא", "קתני", "הכי", "קאמר", "לידע", "אם", "רוח", "הפילה", "אם", "נפל", "הפילה", "ואם", "תמצא", "לומר", "נפל", "הפילה", "לידע", "אם", "זכר", "הוא", "ואם", "נקבה", "היא"]

def words : List String := paragraph2 ++ paragraph3
abbrev remains (initial removed : Bool) := initial && !removed

theorem textualCase (i : Bool) :
    ((words.drop 16).take 5 = ["לא", "תימא", "שהטילה", "נפל", "לבור"] ∧
     (words.drop 23).take 7 = ["שהפילה", "כמין", "נפל", "לבור", "והוי", "ספק", "וספק"]) ∧
    (remains i false = i ∧ remains false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i r : Bool) :
    ((words.drop 42).take 6 = ["אם", "רוח", "הפילה", "אם", "נפל", "הפילה"] ∧
     (words.drop 48).take 5 = ["ואם", "תמצא", "לומר", "נפל", "הפילה"]) ∧
    (remains i r = false ↔ i = false ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

end Talmud.TwoUncertaintiesInThePit
