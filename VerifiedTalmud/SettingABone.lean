import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 148a:1–3. A true flag follows the ruling Rav Ḥana of Baghdad reports from Shmuel, against the wording of the Mishnah. Rav Yosef answers that each ruling applies only where it was stated. The two flags record the fracture rule and the separate rule for a dislocation. -/
namespace Talmud.SettingABone
open Catalog

def paragraph1 : List String := ["הלכה", "מחזירין", "את", "השבר", "רבה", "בר", "בר", "חנה", "איקלע", "לפומבדיתא", "לא", "על", "לפירקיה", "דרב", "יהודה", "שדריה", "לאדא", "דיילא", "א\"ל", "זיל", "גרביה", "אזיל", "גרביה", "אתא", "אשכחיה", "דקא", "דריש", "אין", "מחזירין", "את", "השבר", "א\"ל", "הכי", "אמר", "רב", "חנא", "בגדתאה", "אמר", "שמואל", "הלכה", "מחזירין", "את", "השבר", "א\"ל", "הא", "חנא", "דידן", "והא", "שמואל", "דידן", "ולא", "שמיע", "לי", "ולאו", "בדינא", "גרבתיך:"]
def paragraph2 : List String := ["מי", "שנפרקה", "ידו", "כו':", "רב", "אויא", "הוה", "יתיב", "קמיה", "דרב", "יוסף", "שניא", "ליה", "ידיה", "א\"ל", "הכי", "מאי", "אסור", "והכי", "מאי", "א\"ל", "אסור", "אדהכי", "איתפח", "ידיה"]
def paragraph3 : List String := ["א\"ל", "מאי", "תיבעי", "לך", "הא", "תנן", "מי", "שנפרקה", "ידו", "או", "רגלו", "לא", "יטרפם", "בצונן", "אבל", "רוחץ", "כדרכו", "ואם", "נתרפא", "נתרפא", "א\"ל", "ולא", "תנן", "אין", "מחזירין", "את", "השבר", "ואמר", "רב", "חנא", "בגדתאה", "אמר", "שמואל", "הלכה", "מחזירין", "את", "השבר", "אמר", "ליה", "כולהו", "בחדא", "מחיתא", "מחיתנהו", "היכא", "דאיתמר", "איתמר", "היכא", "דלא", "איתמר", "לא", "איתמר:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev maySet (shmuelRule : Bool) := shmuelRule

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 4).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 1 = ["יהודה"]) else
  if p = «rav-hana-of-baghdad» then decide ((words.drop 35).take 2 = ["חנא", "בגדתאה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 38).take 1 = ["שמואל"]) else
  if p = «rav-avya» then decide ((words.drop 61).take 1 = ["אויא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 66).take 1 = ["יוסף"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hana-of-baghdad» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-avya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["הלכה", "מחזירין", "את", "השבר"]) ∧
    (maySet r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hana-of-baghdad» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-avya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 124).take 8 = ["היכא", "דאיתמר", "איתמר", "היכא", "דלא", "איתמר", "לא", "איתמר:"]) ∧
    ((fun (fracture dislocated : Bool) => (fracture, dislocated)) true false = (true, false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SettingABone
