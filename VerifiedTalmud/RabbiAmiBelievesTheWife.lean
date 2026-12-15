import VerifiedTalmud.Catalog
/-! 65a:6. Claimant 0 is the husband and 1 the wife; the flag says the matter is one between him and her. In such matters she is believed. The first flag says the claimant is the wife, the second that she perceives whether the emission shoots like an arrow. She is certain of it; he is not. -/
namespace Talmud.RabbiAmiBelievesTheWife
open Catalog

def words : List String := ["הוא", "אמר", "מינה", "והיא", "אמרה", "מיניה", "אמר", "רבי", "אמי", "דברים", "שבינו", "לבינה", "נאמנת", "וטעמא", "מאי", "היא", "קיימא", "לה", "ביורה", "כחץ", "הוא", "לא", "קים", "ליה", "ביורה", "כחץ"]

abbrev credited (claimant : Nat) (privateMatter : Bool) : Bool := claimant == 1 && privateMatter
abbrev certain (isWife observed : Bool) : Bool := isWife && observed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 2 = ["רבי", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 6).take 7 = ["אמר", "רבי", "אמי", "דברים", "שבינו", "לבינה", "נאמנת"]) ∧
    (credited 1 true = true ∧ credited 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 16).take 8 = ["קיימא", "לה", "ביורה", "כחץ", "הוא", "לא", "קים", "ליה"]) ∧
    (certain false o = false ∧ certain true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RabbiAmiBelievesTheWife
