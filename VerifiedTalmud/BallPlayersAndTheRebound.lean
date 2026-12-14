import VerifiedTalmud.Catalog
/-! 77b:6–8. He left the court acquitted, so the one who shot is exempt in that case as well. Those who kill intentionally with a rebounding ball are executed; the unwitting are exiled. -/
namespace Talmud.BallPlayersAndTheRebound
open Catalog

def paragraph6 : List String := ["א\"ר", "אשי", "הלכך", "אפילו", "סמנין", "בשוק", "א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "נזדמנו", "לו", "סמנין", "מהו", "אמר", "ליה", "הרי", "יצא", "מבית", "דין", "זכאי"]
def paragraph7 : List String := ["ואמר", "רבא", "זרק", "צרור", "בכותל", "וחזרה", "לאחוריה", "והרגה", "חייב", "ותנא", "תונא", "כגון", "אלו", "המשחקין", "בכדור", "שהרגו", "במזיד", "נהרגין", "בשוגג", "גולין"]
def paragraph8 : List String := ["בשוגג", "גולין", "פשיטא", "במזיד", "נהרגין", "איצטריך", "ליה", "מהו", "דתימא", "התראת", "ספק", "היא", "מי", "יימר", "דהדרה", "קמ\"ל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev exempt (herbsInMarket herbsCameToHand : Bool) := herbsInMarket || herbsCameToHand
abbrev executed (intentional rebounded : Bool) := intentional

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 11).take 2 = ["לרב", "אשי"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 7).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rava» then decide ((words.drop 24).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 11 = ["נזדמנו", "לו", "סמנין", "מהו", "אמר", "ליה", "הרי", "יצא", "מבית", "דין", "זכאי"]) ∧
    (exempt m true = true ∧ (exempt m false = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 4 = ["במזיד", "נהרגין", "בשוגג", "גולין"]) ∧
    (executed true r = true ∧ executed false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BallPlayersAndTheRebound
