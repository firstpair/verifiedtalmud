import VerifiedTalmud.Catalog
/-! 109b:6. The first flag marks the cup of blessing, the second counting toward good. The cup of blessing joins the count for good but not for harm. The Rabbis instituted four cups as a way of freedom, each one a mitzva of its own, so they are not counted in pairs. The speaker, plain Ravina, is left unnamed because the catalog has more than one Ravina. -/
namespace Talmud.RavaOnTheCupOfBlessing
open Catalog

def words : List String := ["רבא", "אמר", "כוס", "של", "ברכה", "מצטרף", "לטובה", "ואינו", "מצטרף", "לרעה", "רבינא", "אמר", "ארבעה", "כסי", "תקינו", "רבנן", "דרך", "חירות", "כל", "חד", "וחד"]

abbrev countsInPairs (cupOfBlessing forGood : Bool) : Bool := !cupOfBlessing || forGood
abbrev separateMitzvot (cups : Nat) (eachFreedom : Bool) : Bool := eachFreedom && cups == 4
abbrev answerer : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["כוס", "של", "ברכה", "מצטרף", "לטובה", "ואינו", "מצטרף", "לרעה"]) ∧
    (answerer = «rava» ∧ countsInPairs true true = true ∧ countsInPairs true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 12).take 9 = ["ארבעה", "כסי", "תקינו", "רבנן", "דרך", "חירות", "כל", "חד", "וחד"]) ∧
    (separateMitzvot 4 true = true ∧ separateMitzvot 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaOnTheCupOfBlessing
