import VerifiedTalmud.Catalog
/-! 64a:4–5. A true flag marks the goat left from the first pair. The second flag marks the principle that a living animal once set aside is rejected for good. -/
namespace Talmud.SecondGoatOfWhichPair
open Catalog

def paragraph4 : List String := ["אמר", "רב", "שני", "שבזוג", "ראשון", "יקרב", "שני", "שבזוג", "שני", "ירעה", "רבי", "יוחנן", "אמר", "שני", "שבזוג", "ראשון", "ירעה", "שני", "שבזוג", "שני", "יקרב"]
def paragraph5 : List String := ["במאי", "קא", "מיפלגי", "רב", "סבר", "בעלי", "חיים", "אינן", "נידחין", "ורבי", "יוחנן", "סבר", "בעלי", "חיים", "נידחין"]

def words : List String := paragraph4 ++ paragraph5
abbrev offeredRav (firstPair : Bool) := firstPair
abbrev offeredYohanan (firstPair : Bool) := !firstPair
abbrev offered (firstPair rejectedForGood : Bool) := firstPair != rejectedForGood

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "שני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 4 = ["רבי", "יוחנן", "אמר", "שני"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 8 = ["שני", "שבזוג", "ראשון", "יקרב", "שני", "שבזוג", "שני", "ירעה"]) ∧
    (offeredRav f ≠ offeredYohanan f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 12 = ["רב", "סבר", "בעלי", "חיים", "אינן", "נידחין", "ורבי", "יוחנן", "סבר", "בעלי", "חיים", "נידחין"]) ∧
    (offered f false = offeredRav f ∧ offered f true = offeredYohanan f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SecondGoatOfWhichPair
