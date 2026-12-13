import VerifiedTalmud.Catalog
/-! 52a:4. Only the two single-purpose uses of the strap occur here. No ruling about mixed motives is inferred. -/
namespace Talmud.StrapIntention
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "תסתיים", "דשמואל", "הוא", "דאמר", "לנוי", "אסור", "לשמר", "מותר", "דאמר", "רב", "הונא", "בר", "חייא", "אמר", "שמואל", "הלכה", "כחנניא"]

def named (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["אמר", "שמואל"]) else
  false
def allowed (guard ornamental : Bool) := guard && !ornamental

theorem guard (g o : Bool) :
    named «rav-yosef-b-chiyya» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 7).take 4 = ["לנוי", "אסור", "לשמר", "מותר"] ∧
    (g ≠ o → (allowed g o = true ↔ o = false)) := by
  cases g <;> cases o <;> decide

theorem reverse (g o : Bool) :
    named «rav-yosef-b-chiyya» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 4).take 3 = ["דשמואל", "הוא", "דאמר"] ∧
    (words.drop 16).take 4 = ["אמר", "שמואל", "הלכה", "כחנניא"] ∧
    (g ≠ o → allowed g o ≠ allowed o g) := by
  cases g <;> cases o <;> decide

end Talmud.StrapIntention
