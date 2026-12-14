import VerifiedTalmud.Catalog
/-! 17b:8. The flag says the piece has a use; the number is its size in handbreadths. A rag with no use does not contract impurity, so the Gemara asks what use a handbreadth has. Rabbi Shimon ben Lakish says in the name of Rabbi Yannai that it is fit to be placed on a donkey, so a useful handbreadth contracts impurity. -/
namespace Talmud.AHandbreadthClothFitForTheDonkey
open Catalog

def words : List String := ["טפח", "על", "טפח", "למאי", "חזי", "ואמר", "רבי", "שמעון", "בן", "לקיש", "משום", "רבי", "ינאי", "הואיל", "וראוי", "(ליטלו)", "על", "גבי", "החמור"]

abbrev contractsImpurity (useful : Bool) (handbreadths : Nat) : Bool := useful && decide (handbreadths ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 4 = ["שמעון", "בן", "לקיש", "משום"]) else
  if p = «rabbi-yannai» then decide ((words.drop 10).take 3 = ["משום", "רבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 5 = ["טפח", "על", "טפח", "למאי", "חזי"]) ∧
    (contractsImpurity false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 13).take 2 = ["הואיל", "וראוי"]) ∧
    (contractsImpurity true 1 = true ∧ contractsImpurity true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AHandbreadthClothFitForTheDonkey
