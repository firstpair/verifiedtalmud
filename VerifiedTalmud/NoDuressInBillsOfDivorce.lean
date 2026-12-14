import VerifiedTalmud.Catalog
/-! 34a:12–15. The arguments are the deadline, the day reached, and whether he married within it. At the thirtieth day, unmarried, the bill takes effect. The flags mark an unmet condition, a claim of duress, and whether duress excuses. In bills of divorce duress is no excuse, so the bill holds; revealing his intent is the dispute of Abaye and Rava. The ruling follows Naḥman, taken as Rav Naḥman bar Ya’akov. -/
namespace Talmud.NoDuressInBillsOfDivorce
open Catalog

def paragraph12 : List String := ["ההוא", "דאמר", "להו", "אי", "לא", "נסיבנא", "עד", "תלתין", "יומין", "ליהוי", "גיטא", "כי", "מטו", "תלתין", "יומין", "אמר", "להו", "הא", "טרחנא"]
def paragraph13 : List String := ["למאי", "ניחוש", "לה", "אי", "משום", "אונסא", "אין", "אונס", "בגיטין", "אי", "משום", "גלויי", "דעתא", "בגיטא", "פלוגתא", "דאביי", "ורבא", "הוא"]
def paragraph14 : List String := ["ההוא", "דאמר", "להו", "אי", "לא", "נסיבנא", "לריש", "ירחא", "דאדר", "ליהוי", "גיטא", "כי", "מטא", "ריש", "ירחא", "דאדר", "אמר", "להו", "אנא", "לריש", "ירחא", "דניסן", "אמרי", "למאי", "ניחוש", "לה", "אי", "משום", "אונס", "אין", "אונס", "בגיטין", "אי", "משום", "גלויי", "דעתא", "פלוגתא", "דאביי", "ורבא"]
def paragraph15 : List String := ["והלכתא", "כנחמן", "והלכתא", "כנחמן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev effective (deadline day : Nat) (married : Bool) : Bool := !married && decide (deadline ≤ day)
abbrev holds (unmet duress duressExcuses : Bool) : Bool := unmet && !(duress && duressExcuses)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 34).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((words.drop 35).take 1 = ["ורבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 77).take 1 = ["כנחמן"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 8 = ["אי", "לא", "נסיבנא", "עד", "תלתין", "יומין", "ליהוי", "גיטא"]) ∧
    (effective 30 30 false = true ∧ effective 30 29 false = false ∧ effective 30 31 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 19).take 9 = ["למאי", "ניחוש", "לה", "אי", "משום", "אונסא", "אין", "אונס", "בגיטין"]) ∧
    (holds true d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NoDuressInBillsOfDivorce
