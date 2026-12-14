import VerifiedTalmud.Catalog
/-! 46a:9–10. The flags record that the law is rabbinic and that the individual stands against many. Rav Pappa goes on to challenge Rava’s claim from other rabbinic laws. The theorem records the model before that challenge. -/
namespace Talmud.IndividualAgainstMany
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "רבא", "לאביי", "מכדי", "עירובין", "דרבנן", "מה", "לי", "יחיד", "במקום", "יחיד", "ומה", "לי", "יחיד", "במקום", "רבים"]
def paragraph10 : List String := ["אמר", "ליה", "רב", "פפא", "לרבא", "ובדרבנן", "לא", "שני", "לן", "בין", "יחיד", "במקום", "יחיד", "ליחיד", "במקום", "רבים"]

def words : List String := paragraph9 ++ paragraph10
abbrev follows (rabbinic againstMany : Bool) := rabbinic || !againstMany

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["רבא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["לאביי"]) else
  if p = «rav-pappa» then decide ((words.drop 20).take 1 = ["פפא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 10 = ["מה", "לי", "יחיד", "במקום", "יחיד", "ומה", "לי", "יחיד", "במקום", "רבים"]) ∧
    (follows true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 22).take 4 = ["ובדרבנן", "לא", "שני", "לן"]) ∧
    (follows r m = false ↔ r = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.IndividualAgainstMany
