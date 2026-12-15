import VerifiedTalmud.Catalog
/-! 87b:22. The first flag marks that the produce is untithed, the second that the owner is bound by the mitzva. Rabbi Yannai says the owner is not bound. Rabbi Yannai states it. -/
namespace Talmud.UntithedProduceNotYetBound
open Catalog

def words : List String := ["אמר", "רבי", "ינאי", "אין", "הטבל", "מתחייב", "במעשר"]

abbrev mustTithe (tevel bound : Bool) : Bool := tevel && bound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 1 = ["ינאי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 3).take 4 = ["אין", "הטבל", "מתחייב", "במעשר"]) ∧
    (mustTithe t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "ינאי"]) ∧
    (mustTithe true false = false ∧ mustTithe true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntithedProduceNotYetBound
