import VerifiedTalmud.Catalog
/-! 30b:4–7. The first flag says the owner put the item out into the public domain, the second that someone else already took it. The rule is stated for straw and hay in the first clause and applies equally to the last. It forbids taking the item from the one who took possession first; taking it from him is robbery. -/
namespace Talmud.StrawPutOutBelongsToWhoeverTakesIt
open Catalog

def paragraph4 : List String := ["תנן", "ההופך", "את", "הגלל", "ברה\"ר", "והוזק", "בהן", "אחר", "חייב", "בנזקו", "ואילו", "כל", "הקודם", "זכה", "לא", "קתני"]
def paragraph5 : List String := ["תנא", "לרישא", "וה\"ה", "לסיפא"]
def paragraph6 : List String := ["והא", "תני", "עלה", "אסורין", "משום", "גזל"]
def paragraph7 : List String := ["כי", "קתני", "אסורין", "משום", "גזל", "אכולה", "מתני'", "קאי", "לאותו", "שקדם", "וזכה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayTake (ownerPutItOut otherTookFirst : Bool) : Bool := ownerPutItOut && !otherTookFirst

theorem textualCase (x : Bool) :
    ((words.drop 16).take 4 = ["תנא", "לרישא", "וה\"ה", "לסיפא"]) ∧
    (mayTake true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (o : Bool) :
    ((words.drop 33).take 4 = ["קאי", "לאותו", "שקדם", "וזכה"]) ∧
    (mayTake o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.StrawPutOutBelongsToWhoeverTakesIt
