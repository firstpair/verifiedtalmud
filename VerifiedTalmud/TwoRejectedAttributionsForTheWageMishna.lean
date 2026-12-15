import VerifiedTalmud.Catalog
/-! 111a:20. Distinguish the bare negation and the one prefixed by the conjunction. Count only the initial objections before the baraita. Recover the two labels in order. This records the opening difficulty without deciding the final authorship. -/
namespace Talmud.TwoRejectedAttributionsForTheWageMishna
open Catalog

def words : List String := ["גמ׳", "מני", "מתני'", "לא", "תנא", "קמא", "דמאחיך", "ולא", "רבי", "יוסי", "ברבי", "יהודה", "מאי", "היא", "דתניא"]

abbrev initialExclusions := words.count "לא"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 8).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 1).take 11 = ["מני", "מתני'", "לא", "תנא", "קמא", "דמאחיך", "ולא", "רבי", "יוסי", "ברבי", "יהודה"]) ∧
    (initialExclusions + words.count "ולא" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 3).take 9 = ["לא", "תנא", "קמא", "דמאחיך", "ולא", "רבי", "יוסי", "ברבי", "יהודה"]) ∧
    ((words.drop 4).take 3 = ["תנא","קמא","דמאחיך"] ∧ (words.drop 8).take 4 = ["רבי","יוסי","ברבי","יהודה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRejectedAttributionsForTheWageMishna
