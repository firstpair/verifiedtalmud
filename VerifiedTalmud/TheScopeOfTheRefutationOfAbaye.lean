import VerifiedTalmud.Catalog
/-! 27a:18. Test the stated objection under a shared-premise requirement. Hold the conflict fixed. Use the aligned explanation that Abaye does not adopt Yose’s view. The objection loses its force even if the statements conflict. -/
namespace Talmud.TheScopeOfTheRefutationOfAbaye
open Catalog

def words : List String := ["והלכתא", "כוותיה", "דאביי", "והא", "איתותב", "ההיא", "רבי", "יוסי", "היא"]

abbrev decisive (acceptsPremise conflicting : Bool) := acceptsPremise && conflicting

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["דאביי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["והלכתא", "כוותיה", "דאביי", "והא", "איתותב"]) ∧
    (decisive a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 4 = ["ההיא", "רבי", "יוסי", "היא"]) ∧
    (decisive false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheScopeOfTheRefutationOfAbaye
