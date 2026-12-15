import VerifiedTalmud.Catalog
/-! 70a:14. Identify the negative phrase inside the question introduced by leima. The following reasoning is outside this fragment. Only the conditional introducer follows the name. Avoid treating the proposed disagreement as a conclusion. -/
namespace Talmud.TheUnfinishedQuestionAboutAkiva
open Catalog

def words : List String := ["גמ׳", "לימא", "מתניתין", "דלא", "כרבי", "עקיבא", "דאי"]

abbrev proposedReading := (words.drop 3).take 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 2 = ["כרבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 5 = ["לימא", "מתניתין", "דלא", "כרבי", "עקיבא"]) ∧
    (proposedReading = ["דלא","כרבי","עקיבא"] ∧ words[1]? = some "לימא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 3 = ["כרבי", "עקיבא", "דאי"]) ∧
    (words.drop 6 = ["דאי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnfinishedQuestionAboutAkiva
