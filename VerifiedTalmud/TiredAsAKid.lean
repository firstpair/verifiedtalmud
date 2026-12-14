import VerifiedTalmud.Catalog
/-! 3b:5. Two, one for each comparison. One likened their weariness to the tired “other thing”, the other to a tired kid. Rav did not speak with the first. -/
namespace Talmud.TiredAsAKid
open Catalog

def words : List String := ["הנהו", "תרי", "תלמידי", "דהוו", "יתבי", "קמיה", "דרב", "חד", "אמר", "שויתינן", "האי", "שמעתא", "כדבר", "אחר", "מסנקן", "וחד", "אמר", "שויתינן", "האי", "שמעתא", "כגדי", "מסנקן", "ולא", "אישתעי", "רב", "בהדי", "דהאיך"]

abbrev refused (comparedToPig comparedToKid : Bool) := comparedToPig && !comparedToKid

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["הנהו", "תרי", "תלמידי", "דהוו", "יתבי", "קמיה", "דרב"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p k : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 22).take 5 = ["ולא", "אישתעי", "רב", "בהדי", "דהאיך"]) ∧
    (refused p k = true ↔ p = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

end Talmud.TiredAsAKid
