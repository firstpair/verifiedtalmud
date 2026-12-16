import VerifiedTalmud.Catalog
/-! 64b:18. Separate the quoted half-kav of legumes from the observation about wine. The word for wine occurs only in the comment on its absence. The closing formula names Rabbi Elazar first as the authority supported and again before his statement, which continues on 65a. -/
namespace Talmud.LegumesAndTheOmissionOfWine
open Catalog

def words : List String := ["ונותן", "לה", "חצי", "קב", "קיטנית:", "ואילו", "יין", "לא", "קתני", "מסייע", "ליה", "לר'", "אלעזר", "דאמר", "ר'", "אלעזר"]

abbrev allowance173 := words.take 5
abbrev omission173 := (words.drop 5).take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["ונותן", "לה", "חצי", "קב", "קיטנית:"] ∧
     (words.drop 5).take 4 = ["ואילו", "יין", "לא", "קתני"]) ∧
    ("יין" ∉ allowance173 ∧ omission173 = ["ואילו","יין","לא","קתני"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 7 = ["מסייע", "ליה", "לר'", "אלעזר", "דאמר", "ר'", "אלעזר"]) ∧
    ((words.filter (· == "אלעזר")).length = 2 ∧ words.getLast? = some "אלעזר") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LegumesAndTheOmissionOfWine
