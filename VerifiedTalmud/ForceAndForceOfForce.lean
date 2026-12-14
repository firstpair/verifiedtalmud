import VerifiedTalmud.Catalog
/-! 60a:6–7. A true flag marks force that is once removed. The first version puts the dispute there and the second in direct force. The ruling prohibited a case of force once removed. On the second version everyone permits that case. -/
namespace Talmud.ForceAndForceOfForce
open Catalog

def paragraph6 : List String := ["מעצרא", "זיירא", "רב", "פפי", "שרי", "רב", "אשי", "ואיתימא", "רב", "שימי", "בר", "אשי", "אסר"]
def paragraph7 : List String := ["בכחו", "כולי", "עלמא", "לא", "פליגי", "דאסיר", "כי", "פליגי", "בכח", "כחו", "איכא", "דאמרי", "בכח", "כחו", "כולי", "עלמא", "לא", "פליגי", "דשרי", "כי", "פליגי", "בכחו", "הוה", "עובדא", "בכח", "כחו", "ואסר", "רב", "יעקב", "מנהר", "פקוד"]

def words : List String := paragraph6 ++ paragraph7
abbrev disputedFirst (indirect : Bool) := indirect
abbrev disputedSecond (indirect : Bool) := !indirect

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 2).take 3 = ["רב", "פפי", "שרי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-pappi» = true ∧
     (words.drop 0).take 2 = ["מעצרא", "זיירא"]) ∧
    (disputedFirst i ≠ disputedSecond i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-pappi» = true ∧
     (words.drop 35).take 5 = ["הוה", "עובדא", "בכח", "כחו", "ואסר"]) ∧
    (disputedFirst true = true ∧ disputedSecond true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ForceAndForceOfForce
