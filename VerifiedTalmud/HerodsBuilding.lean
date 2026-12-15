import VerifiedTalmud.Catalog
/-! 4a:5–6. The flags mark the proof from David’s words and from the call “avrekh” before Joseph. It means kingship, shown by either verse. The flags mark white and blue marble. Rabbah: with both; others say with dark stone. -/
namespace Talmud.HerodsBuilding
open Catalog

def paragraph5 : List String := ["מאי", "רכא", "מלכותא", "דכתיב", "(שמואל", "ב", "ג,", "לט)", "אנכי", "היום", "רך", "ומשוח", "מלך", "ואי", "בעית", "אימא", "מהכא", "(בראשית", "מא,", "מג)", "ויקראו", "לפניו", "אברך"]
def paragraph6 : List String := ["אמרי", "מי", "שלא", "ראה", "בנין", "הורדוס", "לא", "ראה", "בנין", "נאה", "[מימיו]", "במאי", "בנייה", "אמר", "רבה", "באבני", "שישא", "ומרמרא", "איכא", "דאמרי", "באבני", "כוחלא", "שישא", "ומרמרא", "אפיק", "שפה", "ועייל", "שפה", "כי", "היכי", "דנקביל", "סידא", "סבר", "למשעייה", "בדהבא", "אמרו", "ליה", "רבנן", "שבקיה", "דהכי", "שפיר", "טפי", "דמיחזי", "כי", "אידוותא", "דימא"]

def words : List String := paragraph5 ++ paragraph6
abbrev meansKingship (davidVerse josephVerse : Bool) : Bool := davidVerse || josephVerse
abbrev rabbahStones (whiteMarble blueMarble : Bool) : Bool := whiteMarble && blueMarble

def inPassage (p : Person) : Bool :=
  if p = «herod» then decide ((words.drop 28).take 1 = ["הורדוס"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 37).take 1 = ["רבה"]) else
  false

theorem textualCase (d j : Bool) :
    (inPassage «herod» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 5 = ["אנכי", "היום", "רך", "ומשוח", "מלך"]) ∧
    (meansKingship d j = false ↔ d = false ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases j <;> decide

theorem consequence (w b : Bool) :
    (inPassage «herod» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 38).take 3 = ["באבני", "שישא", "ומרמרא"]) ∧
    (rabbahStones w b = true ↔ w = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

end Talmud.HerodsBuilding
