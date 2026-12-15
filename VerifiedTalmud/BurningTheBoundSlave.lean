import VerifiedTalmud.Catalog
/-! 43b:6–9. The flags mark that the goat was bound to the stack and that the slave was bound. When the goat is bound and the slave only adjacent, the owner of the fire is liable; when the slave is bound he is exempt. The flags mark that there was damage to pay and that the act carries capital liability. Reish Lakish places the case where he set fire to the slave’s body itself, so he is subject to the greater penalty and pays no money. -/
namespace Talmud.BurningTheBoundSlave
open Catalog

def paragraph6 : List String := ["א\"ל", "רבא", "אי", "הכי", "אשו", "שלא", "בכוונה", "ע\"פ", "עדים", "נשלם", "דמים"]
def paragraph7 : List String := ["ומנא", "ליה", "לרבא", "דלא", "משלם"]
def paragraph8 : List String := ["אילימא", "מדתנן", "היה", "גדי", "כפות", "לו", "ועבד", "סמוך", "לו", "ונשרף", "עמו", "חייב", "עבד", "כפות", "לו", "וגדי", "סמוך", "לו", "ונשרף", "עמו", "פטור"]
def paragraph9 : List String := ["האמר", "ריש", "לקיש", "כגון", "שהצית", "בגופו", "של", "עבד", "דקם", "ליה", "בדרבה", "מיניה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev liableForGoat (goatBound slaveBound : Bool) : Bool := goatBound && !slaveBound
abbrev paysMoney (damage capital : Bool) : Bool := damage && !capital

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 38).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 10 = ["היה", "גדי", "כפות", "לו", "ועבד", "סמוך", "לו", "ונשרף", "עמו", "חייב"]) ∧
    (liableForGoat g s = true ↔ g = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (d c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 40).take 9 = ["כגון", "שהצית", "בגופו", "של", "עבד", "דקם", "ליה", "בדרבה", "מיניה"]) ∧
    (paysMoney d c = true ↔ d = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.BurningTheBoundSlave
