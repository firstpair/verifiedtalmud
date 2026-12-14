import VerifiedTalmud.Catalog
/-! 96a:2–3. One se’a of pits, the price the angels set. Two; they heard and killed him. Sennacherib is the subject of the story but is not named in these paragraphs. -/
namespace Talmud.SennacheribsVowOfTwoSons
open Catalog

def paragraph2 : List String := ["א\"ל", "הבו", "לי", "מספרא", "א\"ל", "טחון", "חד", "גריוא", "דקשייתא", "וניתן", "לך", "טחן", "חד", "גריוא", "דקשייתא", "ויהבו", "ליה", "מספרתא", "עד", "דאתא", "איחשך", "א\"ל", "זיל", "אייתי", "נורא", "אזל", "ואייתי", "נורא", "בהדי", "דקא", "נפח", "ליה", "אתלי", "ביה", "נורא", "בדיקניה", "אזל", "גזייה", "לרישיה", "ודיקניה", "אמרו", "היינו", "דכתיב", "(ישעיהו", "ז,", "כ)", "וגם", "את", "הזקן", "תספה", "אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "גרירתיה", "לארמאה", "שפיר", "ליה", "איתלי", "ליה", "נורא", "בדיקניה", "ולא", "שבעת", "חוכא", "מיניה"]
def paragraph3 : List String := ["אזל", "אשכח", "דפא", "מתיבותא", "דנח", "אמר", "היינו", "אלהא", "רבא", "דשיזביה", "לנח", "מטופנא", "אמר", "אי", "אזיל", "ההוא", "גברא", "ומצלח", "מקרב", "להו", "לתרין", "בנוהי", "קמך", "שמעו", "בנוהי", "וקטלוהו", "היינו", "דכתיב", "(מלכים", "ב", "יט,", "לז)", "ויהי", "הוא", "משתחוה", "בית", "נסרוך", "אלהיו", "ואדרמלך", "ושראצר", "בניו", "הכהו", "בחרב", "וגו'"]

def words : List String := paragraph2 ++ paragraph3
abbrev sonsPromised : Nat := 2
abbrev seahGround : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «noah» then decide ((words.drop 72).take 1 = ["דנח"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «noah» = true ∧
     (words.drop 11).take 4 = ["טחן", "חד", "גריוא", "דקשייתא"]) ∧
    (g = seahGround → g = 1) := by
  refine ⟨by decide, ?_⟩
  unfold seahGround
  omega

theorem consequence (s : Nat) :
    (inPassage «noah» = true ∧
     (words.drop 86).take 5 = ["מקרב", "להו", "לתרין", "בנוהי", "קמך"]) ∧
    (s = sonsPromised → s = 2) := by
  refine ⟨by decide, ?_⟩
  unfold sonsPromised
  omega

end Talmud.SennacheribsVowOfTwoSons
