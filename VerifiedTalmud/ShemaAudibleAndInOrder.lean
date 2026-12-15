import VerifiedTalmud.Catalog
/-! 32b:22–24. Flags: recited audibly, recited in order; Rabbi (Yehuda HaNasi) learns the order from “the words”, the Rabbis from “and they shall be”. Rabbi requires it from “hear”; the Rabbis hold that one who did not make it audible has fulfilled his obligation. -/
namespace Talmud.ShemaAudibleAndInOrder
open Catalog

def paragraph22 : List String := ["ורבנן", "נמי", "הא", "כתיב", "והיו", "ההוא", "שלא", "יקראנה", "למפרע"]
def paragraph23 : List String := ["ורבי", "שלא", "יקראנה", "למפרע", "מנליה", "נפקא", "ליה", "מדברים", "הדברים", "ורבנן", "דברים", "הדברים", "לא", "משמע", "להו"]
def paragraph24 : List String := ["ורבי", "נמי", "הכתיב", "שמע", "ההוא", "מיבעי", "ליה", "להשמיע", "לאזניך", "מה", "שאתה", "מוציא", "מפיך", "ורבנן", "סברי", "לה", "כמאן", "דאמר", "הקורא", "את", "שמע", "ולא", "השמיע", "לאזנו", "יצא"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev fulfilledShema (p : Person) (audible inOrder : Bool) : Bool := if p = «rabi» then audible && inOrder else inOrder

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 1 = ["ורבי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 5 = ["ורבי", "שלא", "יקראנה", "למפרע", "מנליה"]) ∧
    (fulfilledShema «rabi» a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 37).take 12 = ["ורבנן", "סברי", "לה", "כמאן", "דאמר", "הקורא", "את", "שמע", "ולא", "השמיע", "לאזנו", "יצא"]) ∧
    (fulfilledShema «rabi» a b = (a && b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShemaAudibleAndInOrder
