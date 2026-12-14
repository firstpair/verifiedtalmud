import VerifiedTalmud.Catalog
/-! 56b:1–2. Only to a king, as the verse about Lebanon and the mighty one is expounded. With tongs the snake is removed and killed and the barrel is left whole. -/
namespace Talmud.BarrelOfHoneyAndTheSnake
open Catalog

def paragraph1 : List String := ["איברא", "מלכא", "את", "דאי", "לאו", "מלכא", "את", "לא", "מימסרא", "ירושלים", "בידך", "דכתיב", "(ישעיהו", "י,", "לד)", "והלבנון", "באדיר", "יפול", "ואין", "אדיר", "אלא", "מלך", "דכתיב", "(ירמיהו", "ל,", "כא)", "והיה", "אדירו", "ממנו", "וגו'", "ואין", "לבנון", "אלא", "ביהמ\"ק", "שנאמר", "(דברים", "ג,", "כה)", "ההר", "הטוב", "הזה", "והלבנון", "ודקאמרת", "אי", "מלכא", "אנא", "אמאי", "לא", "קאתית", "לגבאי", "עד", "האידנא", "בריוני", "דאית", "בן", "לא", "שבקינן"]
def paragraph2 : List String := ["אמר", "ליה", "אילו", "חבית", "של", "דבש", "ודרקון", "כרוך", "עליה", "לא", "היו", "שוברין", "את", "החבית", "בשביל", "דרקון", "אישתיק", "קרי", "עליה", "רב", "יוסף", "ואיתימא", "רבי", "עקיבא", "(ישעיהו", "מד,", "כה)", "משיב", "חכמים", "אחור", "ודעתם", "יסכל", "איבעי", "ליה", "למימר", "ליה", "שקלינן", "צבתא", "ושקלינן", "ליה", "לדרקון", "וקטלינן", "ליה", "וחביתא", "שבקינן", "לה"]

def words : List String := paragraph1 ++ paragraph2
abbrev handedOver (isKing besieges : Bool) := isKing && besieges
abbrev barrelBroken (snakeAroundIt tongsUsed : Bool) := snakeAroundIt && !tongsUsed

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 76).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-akiva» then decide ((words.drop 79).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 4 = ["לא", "מימסרא", "ירושלים", "בידך"]) ∧
    (handedOver k true = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 93).take 10 = ["שקלינן", "צבתא", "ושקלינן", "ליה", "לדרקון", "וקטלינן", "ליה", "וחביתא", "שבקינן", "לה"]) ∧
    (barrelBroken true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BarrelOfHoneyAndTheSnake
