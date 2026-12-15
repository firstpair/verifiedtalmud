import VerifiedTalmud.Catalog
/-! 124a:6–7. The Rabbis read “a double portion” as requiring that the firstborn’s two shares adjoin on one border. The function counts the shares of a firstborn and of an ordinary son. The flag says the firstborn declared that he neither takes nor gives a double share. Rabbi (Yehuda HaNasi) learns that he may do so: if he waives, he neither takes a double share of the estate nor pays a double share of the debt. -/
namespace Talmud.DoublePortionAndItsWaiver
open Catalog

def paragraph6 : List String := ["ורבנן", "נמי", "הכתיב", "פי", "שנים", "ההוא", "למיתבא", "ליה", "אחד", "מצרא"]
def paragraph7 : List String := ["ורבי", "נמי", "הכתיב", "לתת", "לו", "ההוא", "שאם", "אמר", "איני", "נוטל", "ואיני", "נותן", "רשאי"]

def words : List String := paragraph6 ++ paragraph7
abbrev portions (firstborn : Bool) : Nat := if firstborn then 2 else 1
abbrev takesDouble (waived : Bool) : Bool := !waived
abbrev givesDouble (waived : Bool) : Bool := !waived

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 10 = ["ורבנן", "נמי", "הכתיב", "פי", "שנים", "ההוא", "למיתבא", "ליה", "אחד", "מצרא"]) ∧
    (portions true = 2 * portions false ∧ portions false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 13 = ["ורבי", "נמי", "הכתיב", "לתת", "לו", "ההוא", "שאם", "אמר", "איני", "נוטל", "ואיני", "נותן", "רשאי"]) ∧
    (takesDouble w = givesDouble w ∧ (takesDouble w = false ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DoublePortionAndItsWaiver
