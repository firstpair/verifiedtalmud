import VerifiedTalmud.Catalog
/-! 43b:10–11. A true flag marks a vineyard with a single owner. All the surviving brothers return, since each can call the widow his wife. -/
namespace Talmud.SharedVineyardNoReturn
open Catalog

def paragraph10 : List String := ["ולוקמה", "בכרם", "של", "שני", "שותפין", "דהאי", "הדר", "אדידיה", "והאי", "הדר", "אדידיה", "אמר", "רב", "פפא", "זאת", "אומרת", "כרם", "של", "שני", "שותפין", "אין", "חוזרין", "עליו", "מערכי", "המלחמה"]
def paragraph11 : List String := ["ומאי", "שנא", "מחמשה", "אחין", "ומת", "אחד", "מהן", "במלחמה", "דכולן", "חוזרין", "התם", "כל", "חד", "וחד", "קרינא", "ביה", "אשתו", "הכא", "כל", "חד", "וחד", "לא", "קרינא", "ביה", "כרמו"]

def words : List String := paragraph10 ++ paragraph11
abbrev returns (soleOwner : Bool) := soleOwner

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 13).take 1 = ["פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 9 = ["כרם", "של", "שני", "שותפין", "אין", "חוזרין", "עליו", "מערכי", "המלחמה"]) ∧
    (returns s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 27).take 8 = ["מחמשה", "אחין", "ומת", "אחד", "מהן", "במלחמה", "דכולן", "חוזרין"]) ∧
    (b = 5 → b - 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SharedVineyardNoReturn
