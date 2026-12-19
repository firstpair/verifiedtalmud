import VerifiedTalmud.Catalog
/-! 52b:1. Cakes forbidden. Permits. -/
namespace Talmud.LentilCakesDispute
open Catalog

def words : List String := ["גמ׳", "ורמינהו", "מן", "העדשים", "אסור", "באשישים", "ור'", "יוסי", "מתיר"]

abbrev forbidden5538 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["ור'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 4 = ["מן", "העדשים", "אסור", "באשישים"]) ∧
    (forbidden5538 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 1 = ["מתיר"]) ∧
    (forbidden5538 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LentilCakesDispute
