import VerifiedTalmud.Catalog
/-! 52b:17–18. The first coordinate records movement and the second susceptibility to impurity. Movement is allowed in either example. On Abaye’s reading of Rava, the distinction applies to unfinished stock. A finished pin can function as a utensil without an eye. -/
namespace Talmud.AbayeOnTheUnfinishedNeedle
open Catalog

def paragraph17 : List String := ["ובשיפא", "דא", "ודא", "אחת", "היא", "והתניא", "מחט", "בין", "נקובה", "בין", "אינה", "נקובה", "מותר", "לטלטלה", "בשבת", "ולא", "אמרינן", "נקובה", "אלא", "לענין", "טומאה", "בלבד"]
def paragraph18 : List String := ["הא", "תרגמא", "אביי", "אליבא", "דרבא", "בגלמי:"]

def words : List String := paragraph17 ++ paragraph18
abbrev status (finished eye : Bool) := (true, finished || eye)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 24).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["דרבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 9 = ["מחט", "בין", "נקובה", "בין", "אינה", "נקובה", "מותר", "לטלטלה", "בשבת"]) ∧
    ((status false e).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["ולא", "אמרינן", "נקובה", "אלא", "לענין", "טומאה", "בלבד"] ∧
     (words.drop 22).take 6 = ["הא", "תרגמא", "אביי", "אליבא", "דרבא", "בגלמי:"]) ∧
    (((status f true).2 ≠ (status f false).2) ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AbayeOnTheUnfinishedNeedle
