import VerifiedTalmud.Catalog
/-! 38a:10–11. A false flag means the owner had not yet despaired, which is what they supposed. After despair he did not hold her as a slave, and the text adds that he did not even require a bill of manumission. -/
namespace Talmud.RedeemedMaidservant
open Catalog

def paragraph10 : List String := ["אמתיה", "דמר", "שמואל", "אשתבאי", "פרקוה", "לשום", "אמהתא", "ושדרוה", "ליה", "שלחו", "ליה", "אנן", "כרשב\"ג", "סבירא", "לן", "את", "אי", "נמי", "כרבנן", "סבירא", "לך", "אנן", "לשום", "אמהתא", "פרקינן", "לה", "ניהלה"]
def paragraph11 : List String := ["ואינהו", "סבור", "לפני", "יאוש", "הוה", "ולא", "היא", "לאחר", "יאוש", "הוה", "ושמואל", "לא", "מיבעי'", "דאשתעבודי", "לא", "משתעבד", "בה", "אלא", "גיטא", "דחירותא", "נמי", "לא", "אצרכה"]

def words : List String := paragraph10 ++ paragraph11
abbrev enslaved (afterDespair : Bool) := !afterDespair

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["דמר", "שמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 5 = ["פרקוה", "לשום", "אמהתא", "ושדרוה", "ליה"]) ∧
    (enslaved false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 5 = ["ולא", "היא", "לאחר", "יאוש", "הוה"]) ∧
    (enslaved a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RedeemedMaidservant
