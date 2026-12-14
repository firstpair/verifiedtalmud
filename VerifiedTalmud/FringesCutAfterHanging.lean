import VerifiedTalmud.Catalog
/-! 11a:12–13. The flags record that the threads were hung and that their ends were cut apart. Cutting after hanging completes the fringes. The model does not require the cutting to come first. -/
namespace Talmud.FringesCutAfterHanging
open Catalog

def paragraph12 : List String := ["אמר", "ליה", "רב", "הונא", "הא", "שמואל", "אמרה", "אהדרינהו", "רב", "יוסף", "לאפיה", "ואמר", "ליה", "אטו", "מי", "קאמינא", "לך", "דלא", "אמרה", "שמואל", "אמרה", "רב", "ואמרה", "שמואל", "אמר", "ליה", "רב", "הונא", "הכי", "קאמינא", "לך", "דשמואל", "אמרה", "ולא", "רב", "דרב", "אכשורי", "מכשר", "כי", "הא", "דרב", "עמרם", "חסידא", "רמא", "תכלתא", "לפרזומא", "דאינשי", "ביתיה", "תלאן", "ולא", "פסק", "ראשי", "חוטין", "שלהן"]
def paragraph13 : List String := ["אתא", "לקמיה", "דרב", "חייא", "בר", "אשי", "אמר", "ליה", "הכי", "אמר", "רב", "מפסקן", "והן", "כשרין", "אלמא", "פסיקתן", "זו", "היא", "עשייתן", "הכא", "נמי", "קציצתן", "זו", "היא", "עשייתן"]

def words : List String := paragraph12 ++ paragraph13
abbrev valid (hung cut : Bool) := hung && cut

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 2 = ["רב", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rav-amram-the-pious» then decide ((words.drop 41).take 2 = ["עמרם", "חסידא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 57).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 62).take 3 = ["הכי", "אמר", "רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 48).take 6 = ["תלאן", "ולא", "פסק", "ראשי", "חוטין", "שלהן"]) ∧
    (valid true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 62).take 6 = ["הכי", "אמר", "רב", "מפסקן", "והן", "כשרין"] ∧
     (words.drop 69).take 4 = ["פסיקתן", "זו", "היא", "עשייתן"]) ∧
    (valid h c = true ↔ h = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.FringesCutAfterHanging
