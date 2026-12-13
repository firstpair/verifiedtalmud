import VerifiedTalmud.Catalog
/-! 89a:6–7. Represent a discounted sale as a separate source of funds. The restriction on outright sale changes the answer only when assets exist and the other route is unavailable. With the discounted route open, the only explanation of having no funds in this model is the absence of assets, independently of the enactment. -/
namespace Talmud.PappaAndThePropertyObjectionAtUsha
open Catalog

def paragraph6 : List String := ["כי", "אתא", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "מבי", "רב", "אמרי", "תנינא", "לתקנת", "אושא", "העבד", "והאשה", "פגיעתן", "רעה", "החובל", "בהן", "חייב", "והם", "שחבלו", "באחרים", "פטורין", "ואי", "ס\"ד", "ליתא", "לתקנת", "אושא", "תזבין", "נכסי", "מלוג", "ותתן", "ליה"]
def paragraph7 : List String := ["ולטעמיך", "נהי", "נמי", "דאיתיה", "לתקנת", "אושא", "ולא", "מצי", "מזבנה", "לגמרי", "תזבין", "לנכסי", "מלוג", "בטובת", "הנאה", "ותתן", "ליה", "אלא", "דלית", "לה", "ה\"נ", "דלית", "לה"]

def words : List String := paragraph6 ++ paragraph7
def funds (assets restriction partialSale : Bool) := assets && (!restriction || partialSale)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 4).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (a p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 31).take 5 = ["תזבין", "נכסי", "מלוג", "ותתן", "ליה"] ∧
     (words.drop 42).take 4 = ["ולא", "מצי", "מזבנה", "לגמרי"] ∧
     (words.drop 49).take 2 = ["בטובת", "הנאה"]) ∧
    (funds a true p ≠ funds a false p ↔ a = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (a r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 34).take 2 = ["ותתן", "ליה"] ∧
     (words.drop 53).take 6 = ["אלא", "דלית", "לה", "ה\"נ", "דלית", "לה"]) ∧
    (funds a r true = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.PappaAndThePropertyObjectionAtUsha
