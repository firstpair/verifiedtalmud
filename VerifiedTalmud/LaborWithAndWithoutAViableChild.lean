import VerifiedTalmud.Catalog
/-! 38b:7–8. The first input marks a viable child, the second counts days of bleeding. Without a child three days suffice. On Rava’s reading the twenty-six days apply where there is a viable child; for a non-viable newborn labor does not exempt her, so three days make her a zava. -/
namespace Talmud.LaborWithAndWithoutAViableChild
open Catalog

def paragraph7 : List String := ["בלא", "ולד", "בתלתא", "נמי", "סגי", "אמר", "רב", "ששת", "אימא", "במקום", "שיש", "ולד", "אמר", "ליה", "רבא", "והא", "בלא", "ולד", "קתני"]
def paragraph8 : List String := ["אלא", "אמר", "רבא", "הכי", "קאמר", "אי", "אפשר", "שתתקשה", "עשרים", "וששה", "יום", "במקום", "שיש", "ולד", "ולא", "תהא", "יולדת", "בזוב", "ובמקום", "שאין", "ולד", "אלא", "נפל", "בתלתא", "נמי", "הויא", "זבה", "מ\"ט", "אין", "קושי", "לנפלים"]

def words : List String := paragraph7 ++ paragraph8
abbrev isZava (viableChild : Bool) (days : Nat) : Bool := decide (days ≥ (if viableChild then 26 else 3))

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 6).take 2 = ["רב", "ששת"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["בלא", "ולד", "בתלתא", "נמי", "סגי"]) ∧
    (isZava false 3 = true ∧ isZava false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 47).take 3 = ["אין", "קושי", "לנפלים"]) ∧
    (isZava true 26 = true ∧ isZava true 25 = false ∧ isZava false 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaborWithAndWithoutAViableChild
