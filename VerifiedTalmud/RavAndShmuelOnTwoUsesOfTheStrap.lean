import VerifiedTalmud.Catalog
/-! 52a:3. For the two uses compared, the rulings disagree exactly on restraint. This first report does not assign either position by name. Permission identifies both the more limited prohibition and a use for restraint. The common ruling on ornament alone identifies neither speaker. -/
namespace Talmud.RavAndShmuelOnTwoUsesOfTheStrap
open Catalog

def words : List String := ["תנן", "התם", "ולא", "ברצועה", "שבין", "קרניה", "אמר", "(ליה)", "ר'", "ירמיה", "בר", "אבא", "פליגי", "בה", "רב", "ושמואל", "חד", "אמר", "בין", "לנוי", "בין", "לשמר", "אסור", "וח\"א", "לנוי", "אסור", "ולשמר", "מותר"]

def barred (strict ornament : Bool) := strict || ornament

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 14).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 1 = ["ושמואל"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 9).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 16).take 7 = ["חד", "אמר", "בין", "לנוי", "בין", "לשמר", "אסור"] ∧
     (words.drop 23).take 5 = ["וח\"א", "לנוי", "אסור", "ולשמר", "מותר"]) ∧
    (barred true o ≠ barred false o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 24).take 2 = ["לנוי", "אסור"] ∧
     (words.drop 26).take 2 = ["ולשמר", "מותר"]) ∧
    (barred s o = false ↔ s = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.RavAndShmuelOnTwoUsesOfTheStrap
