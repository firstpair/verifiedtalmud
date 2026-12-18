import VerifiedTalmud.Catalog
/-! 10a:7–8. The flag says whether she immersed. She immersed. -/
namespace Talmud.ImmersedOnTheEighth
open Catalog

def paragraph7 : List String := ["ומי", "אכלה", "והתנן", "פסח", "הבא", "בטומאה", "לא", "יאכלו", "ממנו", "זבים", "וזבות", "נדות", "ויולדות"]
def paragraph8 : List String := ["ההיא", "לא", "אכלי", "כי", "לא", "טבילן", "כי", "תניא", "ההיא", "דשוחטין", "וזורקין", "עליה", "דהא", "טבלה", "א\"ה", "משמיני", "דיליה", "הוא", "דחזיא"]

def words : List String := paragraph7 ++ paragraph8
abbrev slaughterFor3248 (immersed : Bool) : Bool := immersed

theorem textualCase  :
    ((words.drop 0).take 11 = ["ומי", "אכלה", "והתנן", "פסח", "הבא", "בטומאה", "לא", "יאכלו", "ממנו", "זבים", "וזבות"]) ∧
    (slaughterFor3248 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 8 = ["כי", "תניא", "ההיא", "דשוחטין", "וזורקין", "עליה", "דהא", "טבלה"]) ∧
    (slaughterFor3248 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersedOnTheEighth
