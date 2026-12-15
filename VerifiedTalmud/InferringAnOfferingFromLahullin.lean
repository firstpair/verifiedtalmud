import VerifiedTalmud.Catalog
/-! 13b:9–10. Read the prefix as negation and vary whether negating ordinary status implies an offering. Test only the inference rejected in the question. Leave the final attribution open. -/
namespace Talmud.InferringAnOfferingFromLahullin
open Catalog

def paragraph9 : List String := ["גמ׳", "טעמא", "דאמר", "חולין", "שאוכל", "לך", "הא", "אמר", "לחולין", "שאוכל", "לך", "משמע", "לא", "לחולין", "ליהוי", "אלא", "קרבן"]
def paragraph10 : List String := ["מני", "מתניתין", "אי", "רבי", "מאיר", "הא", "לית", "ליה", "מכלל"]

def words : List String := paragraph9 ++ paragraph10
abbrev inferred (negation implication : Bool) := negation && implication

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 3 = ["חולין", "שאוכל", "לך"] ∧
     (words.drop 6).take 11 = ["הא", "אמר", "לחולין", "שאוכל", "לך", "משמע", "לא", "לחולין", "ליהוי", "אלא", "קרבן"]) ∧
    (inferred true i ≠ inferred false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 7 = ["אי", "רבי", "מאיר", "הא", "לית", "ליה", "מכלל"]) ∧
    (inferred n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.InferringAnOfferingFromLahullin
