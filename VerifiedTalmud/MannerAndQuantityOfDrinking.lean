import VerifiedTalmud.Catalog
/-! 18a:6–7. Use ordinary drinking as a proposed requirement without classifying the fiber or tube. Assume some liquid remains. Compare the two quantity rules conditionally and leave both dilemmas open. -/
namespace Talmud.MannerAndQuantityOfDrinking
open Catalog

def paragraph6 : List String := ["בעי", "רבא", "השקה", "בסיב", "מהו", "בשפופרת", "מהו", "דרך", "שתיה", "בכך", "או", "אין", "דרך", "שתיה", "בכך", "תיקו"]
def paragraph7 : List String := ["בעי", "רב", "אשי", "נשפכו", "מהן", "ונשתיירו", "מהן", "מהו", "תיקו"]

def words : List String := paragraph6 ++ paragraph7
abbrev passesBoth (ordinary fullRequired spilled : Bool) := ordinary && !(fullRequired && spilled)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 17).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (o f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["בעי", "רבא", "השקה", "בסיב", "מהו", "בשפופרת", "מהו"] ∧
     (words.drop 7).take 9 = ["דרך", "שתיה", "בכך", "או", "אין", "דרך", "שתיה", "בכך", "תיקו"]) ∧
    (passesBoth o f false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

theorem consequence (o s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 9 = ["בעי", "רב", "אשי", "נשפכו", "מהן", "ונשתיירו", "מהן", "מהו", "תיקו"]) ∧
    (passesBoth o true s ≠ passesBoth o false s ↔ o = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.MannerAndQuantityOfDrinking
