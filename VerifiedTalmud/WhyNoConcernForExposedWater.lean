import VerifiedTalmud.Catalog
/-! 9b:9. Rabbi Yehoshua ben Levi; the model names him. The flags mark that an impure person might have exposed the waters and that people are presumed careful. Rabbi Yehoshua ben Levi asks why there is no concern; the model has no concern when people are presumed careful. -/
namespace Talmud.WhyNoConcernForExposedWater
open Catalog

def words : List String := ["ואמר", "רבי", "יהושע", "בן", "לוי", "מה", "טעם"]

abbrev concern (impureMayHaveExposed presumedCareful : Bool) : Bool := impureMayHaveExposed && !presumedCareful
abbrev asker : Person := «rabbi-yehoshua-b-levi»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 5 = ["ואמר", "רבי", "יהושע", "בן", "לוי"]) ∧
    (asker = «rabbi-yehoshua-b-levi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 2 = ["מה", "טעם"]) ∧
    (concern i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WhyNoConcernForExposedWater
