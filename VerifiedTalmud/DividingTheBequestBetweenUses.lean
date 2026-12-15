import VerifiedTalmud.Catalog
/-! 103a:16. In Rabbi Yehoshua’s case take flesh as altar-fit and hide as unfit. Compare the two uses for this particular dedication. Model the fund as receiving what is not directed to the altar in the two allocation schemes under consideration. -/
namespace Talmud.DividingTheBequestBetweenUses
open Catalog

def words : List String := ["ואפי'", "לרבי", "יהושע", "דאמר", "אדם", "חולק", "הקדישו", "הני", "מילי", "בשר", "אבל", "עור", "תפיס"]

abbrev goesToAltar (divided fit : Bool) := divided && fit
abbrev maintenance (divided fit : Bool) := !(goesToAltar divided fit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 2 = ["לרבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 9 = ["לרבי", "יהושע", "דאמר", "אדם", "חולק", "הקדישו", "הני", "מילי", "בשר"]) ∧
    (goesToAltar true true = true ∧ goesToAltar true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 3 = ["אבל", "עור", "תפיס"]) ∧
    (maintenance d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DividingTheBequestBetweenUses
