import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 63a:12–13. The first flag marks the messianic age. The second marks this version, in which weapons do not cease then; in the other version they cease. A true flag records that the verse calls the girded sword glory and splendor. The paragraph gives three versions of who asked whom; the model does not choose among them. -/
namespace Talmud.WeaponsInTheMessianicAge
open Catalog

def paragraph12 : List String := ["ואיכא", "דאמרי", "אמרו", "לו", "לר'", "אליעזר", "וכי", "מאחר", "דתכשיטין", "הן", "לו", "מפני", "מה", "הן", "בטלין", "לימות", "המשיח", "אמר", "להן", "אף", "לימות", "המשיח", "אינן", "בטלין", "היינו", "דשמואל", "ופליגא", "דר'", "חייא", "בר", "אבא"]
def paragraph13 : List String := ["א\"ל", "אביי", "לרב", "דימי", "ואמרי", "לה", "לרב", "אויא", "ואמרי", "לה", "רב", "יוסף", "לרב", "דימי", "ואמרי", "לה", "לרב", "אויא", "ואמרי", "לה", "אביי", "לרב", "יוסף", "מ\"ט", "דר\"א", "דאמר", "תכשיטין", "הן", "לו", "דכתיב", "(תהלים", "מה,", "ד)", "חגור", "חרבך", "על", "ירך", "גבור", "הודך", "והדרך"]

def words : List String := paragraph12 ++ paragraph13
abbrev inUse (messianicAge secondVersion : Bool) := !messianicAge || secondVersion
abbrev ornament (verseCallsItSplendor : Bool) := verseCallsItSplendor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["אליעזר", "וכי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 2 = ["היינו", "דשמואל"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 28).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «abaye» then decide ((words.drop 32).take 3 = ["אביי", "לרב", "דימי"]) else
  if p = «rav-dimi» then decide ((words.drop 33).take 2 = ["לרב", "דימי"]) else
  if p = «rav-avya» then decide ((words.drop 37).take 2 = ["לרב", "אויא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 41).take 3 = ["רב", "יוסף", "לרב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rav-avya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 19).take 5 = ["אף", "לימות", "המשיח", "אינן", "בטלין"]) ∧
    (inUse m true = true ∧ (inUse m false = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rav-avya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 64).take 7 = ["חגור", "חרבך", "על", "ירך", "גבור", "הודך", "והדרך"]) ∧
    (ornament s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WeaponsInTheMessianicAge
