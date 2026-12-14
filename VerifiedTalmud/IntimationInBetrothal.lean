import VerifiedTalmud.Catalog
/-! 6b:1–2. That wording is betrothal itself, whatever the rule about partial declarations. Rav Pappa’s question is whether a partial declaration works for betrothal. His exchange with Abaye about Shmuel is taken by the Gemara to imply that it does. -/
namespace Talmud.IntimationInBetrothal
open Catalog

def paragraph1 : List String := ["בעי", "רב", "פפא", "יש", "יד", "לקידושין", "או", "לא", "היכי", "דמי", "אילימא", "דאמר", "לה", "לאשה", "הרי", "את", "מקודשת", "לי", "ואמר", "לחבירתה", "ואת", "נמי", "פשיטא", "היינו", "קידושין", "עצמן", "אלא", "כגון", "דאמר", "לה", "לאשה", "הרי", "את", "מקודשת", "לי", "ואמר", "לה", "לחבירתה", "ואת", "מי", "אמרינן", "ואת", "נמי", "אמר", "לה", "לחבירתה", "ותפסי", "בה", "קידושין", "לחבירתה", "או", "דלמא", "ואת", "חזאי", "אמר", "לה", "לחבירתה", "ולא", "תפסי", "בה", "קידושין", "בחבירתה"]
def paragraph2 : List String := ["ומי", "מיבעי", "ליה", "לרב", "פפא", "והא", "מדאמר", "ליה", "רב", "פפא", "לאביי", "מי", "סבר", "שמואל", "ידים", "שאין", "מוכיחות", "הויין", "ידים", "מכלל", "דסבירא", "ליה", "לרב", "פפא", "דיש", "יד", "לקידושין", "חדא", "מגו", "מאי", "דסבירא", "ליה", "לשמואל", "אמר", "ליה", "לאביי"]

def words : List String := paragraph1 ++ paragraph2
abbrev secondBetrothed (saidAndYouToo intimationsCount : Bool) := saidAndYouToo || intimationsCount

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 72).take 1 = ["לאביי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 75).take 1 = ["שמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 5 = ["ואמר", "לחבירתה", "ואת", "נמי", "פשיטא"]) ∧
    (secondBetrothed true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 86).take 3 = ["דיש", "יד", "לקידושין"]) ∧
    (secondBetrothed false h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.IntimationInBetrothal
