import VerifiedTalmud.Catalog
/-! 52a:11–12. Three parasangs, twelve mil at four mil to the parasang. The pair parted innocently. Abaye judged that a man of his own standing would not have restrained himself, and the elder taught that the greater the man, the greater his inclination. -/
namespace Talmud.ThreeParasangsBehindThem
open Catalog

def paragraph11 : List String := ["כי", "הא", "דאביי", "שמעיה", "לההוא", "גברא", "דקאמר", "לההיא", "אתתא", "נקדים", "וניזיל", "באורחא", "אמר", "איזיל", "אפרשינהו", "מאיסורא", "אזל", "בתרייהו", "תלתא", "פרסי", "באגמא", "כי", "הוו", "פרשי", "מהדדי", "שמעינהו", "דקא", "אמרי", "אורחין", "רחיקא", "וצוותין", "בסימא"]
def paragraph12 : List String := ["אמר", "אביי", "אי", "מאן", "דסני", "לי", "הוה", "לא", "הוה", "מצי", "לאוקומיה", "נפשיה", "אזל", "תלא", "נפשיה", "בעיבורא", "דדשא", "ומצטער", "אתא", "ההוא", "סבא", "תנא", "ליה", "כל", "הגדול", "מחבירו", "יצרו", "גדול", "הימנו"]

def words : List String := paragraph11 ++ paragraph12
abbrev restrained (ordinaryMan greaterMan : Bool) := ordinaryMan && !greaterMan

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["דאביי", "שמעיה"]) else
  false

theorem textualCase (parasangs mil : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 5 = ["אזל", "בתרייהו", "תלתא", "פרסי", "באגמא"]) ∧
    (parasangs = 3 → mil = 4 * parasangs → mil = 12) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 55).take 6 = ["כל", "הגדול", "מחבירו", "יצרו", "גדול", "הימנו"]) ∧
    (restrained o g = true ↔ o = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases g <;> decide

end Talmud.ThreeParasangsBehindThem
